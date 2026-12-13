"""Check a local Lark checkout against finite, explicit languages of repeated blocks.

Run with a path to the repository root. --baseline requires the original fault
to be visible. The usual mode checks for zero discrepancies and compares
source positions with a direct zero-or-more rule.
"""
import argparse
import sys
from collections import Counter
from itertools import product
from pathlib import Path


def count_splits(text, pieces, accept_empty):
    if not text:
        return int(accept_empty)
    counts = [1]
    for end in range(1, len(text) + 1):
        # Every split has exactly one last piece. Repeated entries represent
        # different grammar rules that happen to match the same characters.
        counts.append(sum(
            counts[end - len(piece)] for piece in pieces if text.endswith(piece, 0, end)
        ))
    return counts[-1]


def words(limit):
    for length in range(limit + 1):
        for word in product("ab", repeat=length):
            yield "".join(word)


def alternatives():
    # The Boolean indicates whether a single block can disappear.
    yield "A?", ["a"], True
    yield "/a/?", ["a"], True
    yield "item?", ["a"], True
    yield "(A B)?", ["ab"], True
    yield "(A | B)?", ["a", "b"], True
    yield "A? B?", ["a", "b", "ab"], True
    yield "A? | B?", ["a", "b"], True
    yield "A B? | B?", ["a", "b", "ab"], True
    yield "(A B)? (B A)?", ["ab", "ba", "abba"], True
    yield "A~0..2", ["a", "aa"], True
    yield "A~0", [], True
    yield "_left | _right |", ["a", "a"], True
    yield "_left | _right", ["a", "a"], False
    yield "A B?", ["a", "ab"], False
    yield "A? B", ["ab", "b"], False
    yield "A | B", ["a", "b"], False
    yield "A | A A | B", ["a", "aa", "b"], False
    yield "A B | B A |", ["ab", "ba"], True


def evaluate(expr, pieces, nullable, op, lexer, limit):
    from lark import Lark, Token, UnexpectedInput
    from lark.visitors import CollapseAmbiguities

    grammar = f"""
        start: ({expr}){op}
        A: "a"
        B: "b"
        item: A
        _left: A
        _right: A
    """
    parser = Lark(grammar, parser="earley", lexer=lexer, ambiguity="explicit")
    for text in words(limit):
        expected = count_splits(text, pieces, op == "*" or nullable)
        try:
            tree = parser.parse(text)
        except UnexpectedInput:
            parses = []
        else:
            parses = CollapseAmbiguities().transform(tree)
        for parse in parses:
            assert parse.data == "start"
            tokens = parse.scan_values(lambda value: isinstance(value, Token))
            assert "".join(tokens) == text, (grammar, text, parse)
        yield text, expected, len(parses)


def check_counts(baseline):
    totals = Counter()
    errors = Counter()
    for expr, pieces, nullable in alternatives():
        for op, lexer in product("*+", ("basic", "dynamic", "dynamic_complete")):
            for text, expected, actual in evaluate(expr, pieces, nullable, op, lexer, 6):
                group = "nullable" if nullable else "control"
                totals[group] += 1
                kind = "rejected" if expected == 0 else "unique" if expected == 1 else "multiple"
                totals[kind] += 1
                if actual != expected:
                    # A mismatch in recognition is a separate, more serious error.
                    assert bool(expected) == bool(actual), (expr, op, lexer, text)
                    errors[group] += 1
                    if errors[group] == 1:
                        print(f"First {group} mismatch: ({expr}){op}, {lexer}, {text!r}, "
                              f"expected {expected}, got {actual}")
    total = totals["nullable"] + totals["control"]
    print(f"Count agreement: {total - sum(errors.values())}/{total}")
    print(f"Count errors: {sum(errors.values())}")
    print(f"Control errors: {errors['control']} of {totals['control']}")
    print(f"Rejected: {totals['rejected']}, unique: {totals['unique']}, "
          f"multiple: {totals['multiple']}")
    assert not errors["control"]
    assert bool(errors["nullable"]) == baseline


def check_equal_trees(baseline):
    """Compare three grammars with identical visible trees but different derivations."""
    from lark import Lark
    from lark.visitors import CollapseAmbiguities

    print("Input, optionals, two rules, two rules plus an empty option")
    for n in range(1, 9):
        text = "abcdefgh"[:n]
        terminals = "\n".join(f'{ch.upper()}: "{ch}"' for ch in text)
        groups = " ".join(f"({name}?)*" for name in text.upper())
        choices = " | ".join(text.upper())
        rules = f"_left: {choices}\n_right: {choices}"
        forms = [f"start: {groups}",
                 f"start: (_left | _right)*\n{rules}",
                 f"start: (_left | _right | )*\n{rules}"]
        expected = [2**n, 2**n, 2**(n + 1)] if baseline else [1, 2**n, 2**n]
        for lexer in ("basic", "dynamic", "dynamic_complete"):
            counts = []
            visible = set()
            for form in forms:
                parser = Lark(f"{form}\n{terminals}", parser="earley", lexer=lexer,
                              ambiguity="explicit")
                trees = CollapseAmbiguities().transform(parser.parse(text))
                visible.update(trees)
                counts.append(len(trees))
            assert counts == expected, (text, lexer, counts)
            assert len(visible) == 1
            tree = visible.pop()
            assert tree.data == "start" and "".join(tree.children) == text
        print(text, *counts)


def signature(node):
    from lark import Token

    if node is None:  # An omitted [] placeholder.
        return None
    if isinstance(node, Token):
        return node.type, str(node), node.start_pos, node.end_pos
    fields = ("line", "column", "end_line", "end_column", "start_pos", "end_pos",
              "container_start_pos", "container_end_pos")
    positions = tuple(getattr(node.meta, field, None) for field in fields)
    return str(node.data), positions, tuple(signature(child) for child in node.children)


def recognize(parser, text):
    from lark import UnexpectedInput

    try:
        return signature(parser.parse(text))
    except UnexpectedInput:
        return None


def check_positions():
    """Compare explicit empty alternatives with an equivalent direct star."""
    from lark import Lark

    parsers = [("earley", "basic"), ("earley", "dynamic"),
               ("earley", "dynamic_complete"), ("lalr", "basic"), ("lalr", "contextual")]
    atoms = ("item", "A", "/a/", '"a"')
    samples = ("", "a", "aa", "a a", " a  a ", "aaaa", "b", "ab", "ba", " a" * 16)
    checks = 0
    for (parser, lexer), atom, keep, wrap in product(parsers, atoms, (True, False), (True, False)):
        # The parent LALR grammar with a bare nullable repetition has a
        # reduce/reduce conflict at EOF. Use a terminator in the unwrapped
        # LALR cases so both versions compile and can be compared.
        end_marker = "!" if parser == "lalr" and not wrap else ""
        prefix, suffix = ('"<"', '">"') if wrap else ("", '"!"' if end_marker else "")

        def make(body):
            grammar = f"""
                start: {prefix} {body} {suffix}
                item: A
                A: "a"
                %ignore " "
            """
            return Lark(grammar, parser=parser, lexer=lexer, keep_all_tokens=keep,
                        propagate_positions=True)

        reference = make(atom + "*")
        for op, argument in product("*+", (atom + "?", atom + " |", atom + "~0..1")):
            body = f"({argument}){op}"
            trial = make(body)
            for content in samples:
                text = f"<{content}>" if wrap else content + end_marker
                left = recognize(reference, text)
                right = recognize(trial, text)
                assert left == right, (parser, lexer, body, keep, wrap, text, left, right)
                checks += 1
    print(f"Tree, position and rejection comparisons passed: {checks}")


def check_shared_prefixes():
    """Check that a shared initial A does not force the parser to choose A C."""
    from lark import Lark

    samples = ["".join(letters) for size in range(5)
               for letters in product("abc", repeat=size)]
    parsers = [("earley", "basic"), ("earley", "dynamic"),
               ("earley", "dynamic_complete"), ("lalr", "basic"), ("lalr", "contextual")]
    accepted_words = {"a" * n + "b" for n in range(4)} | {"ac"}
    checks = accepted = 0
    for (algorithm, lexer), op, block in product(parsers, "*+", ("A?", "A |", "A~0..1")):
        grammar = f"""
            start: ({block}){op} B -> left
                 | A C           -> right
            A: "a"
            B: "b"
            C: "c"
        """
        parser = Lark(grammar, parser=algorithm, lexer=lexer, propagate_positions=True)
        for text in samples:
            valid = text in accepted_words
            result = recognize(parser, text)
            assert (result is not None) == valid, (algorithm, lexer, grammar, text)
            if valid:
                name, positions, children = result
                assert name == ("right" if text == "ac" else "left")
                assert positions[4:6] == (0, len(text))
                expected = tuple((c.upper(), c, i, i + 1) for i, c in enumerate(text))
                assert children == expected
                accepted += 1
            checks += 1
    assert (checks, accepted) == (3630, 150)
    print(f"Shared-prefix comparisons passed: {checks} ({accepted} accepted)")

    # A different risk is consuming an A needed by a required suffix.
    # Use star here. Some old LALR plus grammars already reject "ab".
    checks = accepted = 0
    for (algorithm, lexer), block in product(parsers, ("A?", "A |", "A~0..1")):
        grammar = f'start: ({block})* A B\nA: "a"\nB: "b"'
        parser = Lark(grammar, parser=algorithm, lexer=lexer, propagate_positions=True)
        for text in samples:
            valid = text in {"ab", "aab", "aaab"}
            result = recognize(parser, text)
            assert (result is not None) == valid, (algorithm, lexer, grammar, text)
            if valid:
                name, positions, children = result
                assert name == "start" and positions[4:6] == (0, len(text))
                assert "".join(token[1] for token in children) == text
                accepted += 1
            checks += 1
    assert (checks, accepted) == (1815, 45)
    print(f"Required-suffix comparisons passed: {checks} ({accepted} accepted)")


def check_reconstruction():
    from lark import Lark
    from lark.reconstruct import Reconstructor

    class Passthrough:
        always_accept = ("END",)

        def process(self, stream):
            return stream

    grammar = 'start: (A?)* B | A C\nA: "a"\nB: "b"\nC: "c"\nEND: "!"'
    checks = 0
    for algorithm, postlex in product(("earley", "lalr"), (None, Passthrough())):
        parser = Lark(grammar, parser=algorithm, lexer="basic",
                      postlex=postlex, maybe_placeholders=False)
        builder = Reconstructor(parser)
        for text in ("b", "ab", "aab", "ac"):
            tree = parser.parse(text)
            assert builder.reconstruct(tree, insert_spaces=False) == text
            checks += 1
    print(f"Reconstruction round trips passed: {checks}")


def check_lalr_stability():
    """Compare generated rules, errors, complete trees and positions across revisions."""
    from hashlib import sha256
    import json
    from lark import GrammarError, Lark

    blocks = ("A?", "item?", "A~0..1", "A |", "A? B?", "[A]", "A? B", "A | B",
              "(A B)?", "B? | A")
    contexts = ("{}", "{} B | A C", "{} A B", "B {} C", "[B] {} C", "({})? C")
    inputs = ["".join(letters) for size in range(5)
              for letters in product("abc", repeat=size)]
    records = []
    compiled = accepted = 0
    for lexer, block, op, pattern, keep in product(
            ("basic", "contextual"), blocks, "*+", contexts, (True, False)):
        rule = pattern.format(f"({block}){op}")
        grammar = f'start: {rule}\nitem: A\nA: "a"\nB: "b"\nC: "c"'
        try:
            parser = Lark(grammar, parser="lalr", lexer=lexer, keep_all_tokens=keep,
                          propagate_positions=True)
        except GrammarError:
            records.append((lexer, rule, keep, "GrammarError"))
            continue
        compiled += 1
        rules = [(str(r), r.order, r.alias, repr(r.options), r.options.empty_indices)
                 for r in parser.rules]
        results = [recognize(parser, word) for word in inputs]
        accepted += sum(result is not None for result in results)
        records.append((lexer, rule, keep, rules, results))

    assert (len(records), compiled, compiled * len(inputs), accepted) == (480, 400, 48400, 2624)
    print(f"LALR: {compiled}/{len(records)} configurations compiled, "
          f"{compiled * len(inputs)} input outcomes, {accepted} accepted")
    # Compare digests across the two fresh Python processes in the same run.
    data = json.dumps((inputs, records), sort_keys=True).encode("utf-8")
    print("LALR rules and outcomes:", sha256(data).hexdigest())


def check_visibility(expected_errors):
    """Token equality for matching can differ from token visibility in the parse tree."""
    from hashlib import sha256
    from lark import Lark, Tree

    digest = sha256()

    lexers = ("basic", "dynamic", "dynamic_complete")
    forms = [
        '("a"?)*', '("a"?)+', '("a" | )*', '("a")+', '"a"+',
        '("a")*', '"a"*', '("a"~0..1)+', '("a" | "b")+',
    ]
    mismatches = []
    total = 0
    for lexer, named, reverse, a, b in product(lexers, (False, True), (False, True), forms, forms):
        kept = "shown: " + a.replace('"a"', "A") if named else "!shown: " + a
        hidden = "hidden: " + b
        rules = [hidden, kept] if reverse else [kept, hidden]
        grammar = 'start: shown "-" hidden\n' + "\n".join(rules)
        if named:
            grammar += '\nA: "a"'
        parser = Lark(grammar, parser="earley", lexer=lexer, ambiguity="resolve")
        for left, right in ((1, 1), (3, 2), (2, 3)):
            text = "a" * left + "-" + "a" * right
            got = parser.parse(text)
            digest.update(repr((grammar, lexer, text, got)).encode("utf-8"))
            expected = Tree("start", [Tree("shown", ["a"] * left), Tree("hidden", [])])
            if got != expected:
                mismatches.append((grammar, lexer, text, got, expected))
            total += 1
    print(f"Single-token visibility: {total - len(mismatches)}/{total}")
    assert (total, len(mismatches)) == (2916, expected_errors[0]), mismatches[:1]

    # A named reference keeps its token, while a quoted literal drops it.
    # Cover every pair of choices, including keeping only A vs only B.
    def symbols(mask):
        return " ".join(t if mask & (1 << i) else f'"{t.lower()}"' for i, t in enumerate("AB"))

    def visible(mask):
        return [t for i, t in enumerate("ab") if mask & (1 << i)]

    mismatches = []
    total = 0
    for lexer, a, b, pattern in product(lexers, range(4), range(4), ("({})+", "(({})?)*", "({} | )*")):
        grammar = (
            'start: left "-" right\nA: "a"\nB: "b"\n'
            f"left: (({symbols(a)})?)*\nright: {pattern.format(symbols(b))}"
        )
        parser = Lark(grammar, parser="earley", lexer=lexer, ambiguity="resolve")
        for left, right in ((1, 1), (1, 2), (2, 1), (2, 3)):
            text = "ab" * left + "-" + "ab" * right
            got = parser.parse(text)
            digest.update(repr((grammar, lexer, text, got)).encode("utf-8"))
            expected = Tree("start", [
                Tree("left", visible(a) * left),
                Tree("right", visible(b) * right),
            ])
            if got != expected:
                mismatches.append((grammar, lexer, text, got, expected))
            total += 1
    print(f"Paired-token visibility: {total - len(mismatches)}/{total}")
    assert (total, len(mismatches)) == (576, expected_errors[1]), mismatches[:1]
    print("Token outcomes:", digest.hexdigest())


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--baseline", action="store_true")
    mode.add_argument("--before-filters", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        cli.error("Run with Python assertions enabled")
    root = args.checkout.resolve()
    sys.path.insert(0, str(root))
    import lark

    assert Path(lark.__file__).resolve() == root / "lark" / "__init__.py"
    print("Checking", lark.__file__)
    if args.before_filters:
        check_visibility((1476, 432))
        return
    check_visibility((540, 144) if args.baseline else (0, 0))
    check_counts(args.baseline)
    check_equal_trees(args.baseline)
    check_lalr_stability()
    if not args.baseline:
        check_positions()
        check_shared_prefixes()
        check_reconstruction()


if __name__ == "__main__":
    main()
