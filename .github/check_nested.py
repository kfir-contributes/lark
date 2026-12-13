"""Check nested Earley repetitions in the forest and in the public tree API.

Use --baseline for the revision that handled direct empty alternatives only.
No timings enter the assertions. The width check counts grammar symbols.
"""
import argparse
import sys
from collections import Counter
from graphlib import CycleError
from itertools import product
from math import comb
from pathlib import Path


LEXERS = ("basic", "dynamic", "dynamic_complete")


def distributions(n, slots):
    # Choose a final nonempty block, distribute its identical letters over
    # the slots (stars and bars), then count the possible preceding blocks.
    counts = [1]
    for length in range(1, n + 1):
        counts.append(sum(
            comb(k + slots - 1, k) * counts[length - k]
            for k in range(1, length + 1)
        ))
    return counts[n]


def batches(text):
    # A block has a's then b's then c's. A descent forces a boundary.
    # At every other boundary either choice is legal, independently.
    return 2 ** sum(x <= y for x, y in zip(text, text[1:]))


def cases():
    """Yield expression, text, expected count and whether the earlier rule worked."""
    for ops in ("*", "+", "**", "++", "*+", "+*", "***", "+++", "+*+", "*+**", "***+++"):
        for step, ways in (("A?", 1), ("_a | _b | ", 2)):
            for op in ops:
                step = f"({step}){op}"
            for n in (*range(5), 8, 12, 16, 22, 32):
                # Each gap can close any number of inner levels, including zero.
                yield step, "a" * n, ways ** n * len(ops) ** max(0, n - 1), len(ops) == 1
    for op in ("*", "+"):
        for n in range(6):
            for letters in product("abc", repeat=n):
                text = "".join(letters)
                yield "((A?)* (B?)+ (C?)*)" + op, text, batches(text), False
        for slots in (1, 2, 3, 5, 10, 19):
            expr = "(" + " ".join(["(A?)*"] * slots) + ")" + op
            for n in (0, 1, 2, 3, 4, 6):
                yield expr, "a" * n, distributions(n, slots), False
        for text in ("", "b", "ab", "baab", "aaabaabb"):
            yield "((A?)* B)" + op, text, int(bool(text) or op == "*"), True
        for text in ("", "a", "aa"):
            yield '(("a"~0)* (A?)*)' + op, text, 2 ** max(len(text) - 1, 0), False
        yield '(("a"~0)*)' + op, "", 1, False


def check_counts(baseline):
    from lark import Lark
    from lark.exceptions import UnexpectedInput
    from lark.visitors import CollapseAmbiguities
    from check_forests import count_derivations

    rules = 'A: "a"\nB: "b"\nC: "c"\n_a: A\n_b: A'
    for lexer in LEXERS:
        forests, explicit = {}, {}
        cycles = matched = expanded = 0
        for expr, text, expected, control in cases():
            grammar = f"start: {expr}\n{rules}"
            if expr not in forests:
                forests[expr] = Lark(grammar, parser="earley", lexer=lexer, ambiguity="forest")
            try:
                actual, _ = count_derivations(forests[expr].parse(text))
            except UnexpectedInput:
                actual = 0
            except CycleError:
                if not baseline or control:
                    raise
                cycles += 1
                continue
            assert control or not baseline, ("Expected a cycle", lexer, expr, text)
            assert actual == expected, (lexer, expr, text, expected, actual)
            matched += 1
            if 0 < expected <= 32 and len(text) <= 3 and len(expr) <= 36:
                if expr not in explicit:
                    explicit[expr] = Lark(grammar, parser="earley", lexer=lexer, ambiguity="explicit")
                trees = CollapseAmbiguities().transform(explicit[expr].parse(text))
                assert len(trees) == expected, (lexer, expr, text, expected, len(trees))
                assert all("".join(tree.children) == text for tree in trees), (lexer, expr, text)
                expanded += 1
        print(f"{lexer}: {cycles} cycles, {matched} matched, {expanded} explicit checks")
        assert (cycles, matched, expanded) == ((988, 50, 21) if baseline else (0, 1038, 201))


def check_width():
    from lark import Lark

    for width in (1, 2, 3, 5, 10, 19, 40, 80, 120, 240):
        expr = "(" + " ".join(["(A?)*"] * width) + ")*"
        parser = Lark(f'start: {expr}\nA: "a"', parser="earley", ambiguity="forest")
        size = sum(len(r.expansion) for r in parser.rules)
        print(f"Width {width}: {len(parser.rules)} productions, {size} symbols")
        assert size <= 3 * width + 6


def check_shapes():
    from lark import Lark
    from lark.visitors import CollapseAmbiguities

    pairs = (
        ('((A?)* (B?)*)+', '(("a"?)+ ("b"?)+)*', "ab", ""),
        ('((A?)+ ("b"?)*)*', '(("a"?)* (B?)+)+', "a", "b"),
    )
    left_samples = ("", "a", "b", "ab", "aa", "ba", "bb", "aab", "bba", "aba")
    right_samples = ("", "a", "b", "ab", "ba", "ababa", "aaab")
    header = 'start: kept DASH hidden\nDASH: "-"\nA: "a"\nB: "b"\n'
    cases_checked = trees_checked = 0
    for lexer in LEXERS:
        for pair, keep_all, force_left, reverse in product(pairs, (False, True), (False, True), (False, True)):
            lhs, rhs, visible_l, visible_r = pair
            left_rule = ("!" if force_left else "") + "kept: " + lhs
            right_rule = "hidden: " + rhs
            rules = [left_rule, right_rule]
            if reverse:
                rules.reverse()
            parser = Lark(header + "\n".join(rules), parser="earley", lexer=lexer,
                          ambiguity="explicit", propagate_positions=True, keep_all_tokens=keep_all)
            for left, right in product(left_samples, right_samples):
                text = left + "-" + right
                trees = CollapseAmbiguities().transform(parser.parse(text))
                assert len(trees) == batches(left) * batches(right)
                for tree in trees:
                    first, dash, last = tree.children
                    assert (first.data, dash.type, last.data) == ("kept", "DASH", "hidden")
                    assert (dash.start_pos, dash.end_pos) == (len(left), len(left) + 1)
                    for child, word, offset, visible in (
                        (first, left, 0, "ab" if force_left else visible_l),
                        (last, right, len(left) + 1, visible_r),
                    ):
                        expected = [
                            (c.upper(), c, i, i + 1)
                            for i, c in enumerate(word, offset) if keep_all or c in visible
                        ]
                        actual = [(t.type, t.value, t.start_pos, t.end_pos) for t in child.children]
                        assert actual == expected, (lexer, rules, text, expected, actual)
                cases_checked += 1
                trees_checked += len(trees)

        aliases = 'start: ((A?)*)* -> one\n     | ((A?)+ (A?)+)* -> two\nA: "a"'
        parser = Lark(aliases, parser="earley", lexer=lexer, ambiguity="explicit")
        for n in range(5):
            trees = CollapseAmbiguities().transform(parser.parse("a" * n))
            expected = dict(one=distributions(n, 1), two=distributions(n, 2))
            assert Counter(t.data for t in trees) == expected
            assert all(list(t.children) == ["a"] * n for t in trees)
            cases_checked += 1
            trees_checked += len(trees)
    print(f"Token and alias checks: {cases_checked} inputs, {trees_checked} trees")
    assert (cases_checked, trees_checked) == (3375, 15948)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    cli.add_argument("--baseline", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        cli.error("Run with Python assertions enabled")
    root = args.root.resolve()
    sys.path[:0] = [str(root), str(Path(__file__).resolve().parent)]
    import lark

    assert Path(lark.__file__).resolve() == root / "lark" / "__init__.py"
    check_counts(args.baseline)
    if not args.baseline:
        check_width()
        check_shapes()


if __name__ == "__main__":
    main()
