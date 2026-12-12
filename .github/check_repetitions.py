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
        prefix, suffix = ('"<"', '">"') if wrap else ("", "")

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
                text = f"<{content}>" if wrap else content
                left = recognize(reference, text)
                right = recognize(trial, text)
                assert left == right, (parser, lexer, body, keep, wrap, text, left, right)
                checks += 1
    print(f"Tree, position and rejection comparisons passed: {checks}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    cli.add_argument("--baseline", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        cli.error("Run with Python assertions enabled")
    root = args.checkout.resolve()
    sys.path.insert(0, str(root))
    import lark

    assert Path(lark.__file__).resolve() == root / "lark" / "__init__.py"
    print("Checking", lark.__file__)
    check_counts(args.baseline)
    check_equal_trees(args.baseline)
    if not args.baseline:
        check_positions()


if __name__ == "__main__":
    main()
