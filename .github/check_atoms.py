"""Reproduce optional-atom range behavior on a pinned Lark source tree.

Use Python 3.10+ and pass the directory containing the lark package.
Pass --before for the parent revision or the upstream baseline. No
incorrect case is allowed to build an unbounded list of duplicate trees.
"""
import argparse
from graphlib import CycleError
from itertools import product
from math import prod
from pathlib import Path
import sys


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    cli.add_argument("--before", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        cli.error("Run with assertions enabled")
    root = args.root.resolve()
    sys.path[:0] = [str(root), str(Path(__file__).resolve().parent)]
    import lark
    from lark import Lark, UnexpectedInput
    from lark.visitors import CollapseAmbiguities
    from check_forests import count_derivations
    from check_ranges import partitions

    assert Path(lark.__file__).resolve() == root / "lark" / "__init__.py"
    check_baselines(Lark, count_derivations, args.before)
    named_control(Lark, count_derivations)
    if not args.before:
        token_controls(Lark)
        unary(Lark, UnexpectedInput, CollapseAmbiguities, count_derivations, partitions)
        mixed(Lark, CollapseAmbiguities, count_derivations)


LETTERS = "abcd"
LEXERS = ("basic", "dynamic", "dynamic_complete")
MIXED = "(a? b? c? d?)~1..100"
RULES = '\na: "a"\nb: "b"\nc: "c"\nd: "d"'


def grouped(pattern, outer):
    return f"({pattern}){outer}" if outer else pattern


def check_baselines(Lark, count_derivations, before):
    from lark.load_grammar import SimplifyRule_Visitor

    def derivations(expr, n):
        grammar = 'start: ' + expr + '\nA: "a"'
        forest = Lark(grammar, parser="earley", lexer="basic", ambiguity="forest")
        try:
            return count_derivations(forest.parse("a" * n))[0]
        except CycleError:
            return "cycle"

    for pattern, n, old in [
        ("(A?)~0..50", 0, 15),
        ("(A?)~0..50", 1, 117),
        ("(A?)~0..50", 2, 635),
        ("(A?)~50", 1, 25),
        ("(A?)~1000000", 1, 250000),
        ("((A?)~0..50)*", 1, "cycle"),
    ]:
        result = derivations(pattern, n)
        print(f"{pattern}, length {n}: {result}")
        assert result == (old if before else 1), (pattern, n, result)

    # This is a deterministic work counter, not a wall-clock benchmark.
    # Stop both versions early if the simplifier exceeds a fixed budget.
    class VisitLimit(Exception):
        pass

    original = SimplifyRule_Visitor.expansion
    budget = 5000

    def tracked(self, tree):
        nonlocal visits
        visits += 1
        if visits > budget:
            raise VisitLimit()
        return original(self, tree)

    for grammar in ['start: (A?)~49\nA: "a"', "start: " + MIXED + RULES]:
        visits = 0
        SimplifyRule_Visitor.expansion = tracked
        try:
            parser = Lark(grammar, parser="earley", lexer="basic", ambiguity="forest")
        except VisitLimit:
            assert before
            print(grammar.splitlines()[0], "stopped after", budget, "visits")
        else:
            assert not before and visits < 200
            print(grammar.splitlines()[0], visits, "visits,", len(parser.rules), "rules")
        finally:
            SimplifyRule_Visitor.expansion = original


def named_control(Lark, count_derivations):
    # A named empty item contributes a child, so which position contains
    # the letter matters. There are 1 + 2 + ... + 50 valid positions.
    grammar = 'start: item~0..50\nitem: A?\nA: "a"'
    forest = Lark(grammar, parser="earley", lexer="basic", ambiguity="forest")
    expected = sum(range(1, 51))
    assert count_derivations(forest.parse("a"))[0] == expected
    tree = Lark(grammar, parser="earley", lexer="basic", ambiguity="explicit").parse("a")
    assert tree.data == "_ambig" and len(tree.children) == expected
    choices = set()
    for t in tree.children:
        assert all(node.data == "item" for node in t.children)
        full = [i for i, node in enumerate(t.children) if node.children]
        assert len(full) == 1 and t.children[full[0]].children == ["a"]
        choices.add((len(t.children), full[0]))
    assert choices == {(n, i) for n in range(1, 51) for i in range(n)}
    print("Named empty item:", len(choices), "different results")


def token_controls(Lark):
    # The same string can be a filtered literal on one side and a
    # visible named terminal on the other. Exercise both rule orders.
    cases = 0
    forms = ["{part}~0..50", "{part}~50", "{part}~25..50"]
    for lexer, first, second, rev, swap in product(LEXERS, forms, forms, (0, 1), (0, 1)):
        parts = ['((A "b")?)', '(("a" B)?)']
        if swap:
            parts.reverse()
        rules = ["left: " + first.format(part=parts[0]), "right: " + second.format(part=parts[1])]
        if rev:
            rules.reverse()
        grammar = 'start: left "-" right\nA: "a"\nB: "b"\n' + "\n".join(rules)
        parser = Lark(grammar, parser="earley", lexer=lexer, ambiguity="explicit", propagate_positions=True)
        tree = parser.parse("ab-ab")
        assert tree.data == "start" and [n.data for n in tree.children] == ["left", "right"]
        assert all(len(n.children) == 1 for n in tree.children)
        tokens = [n.children[0] for n in tree.children]
        actual = [(t.type, str(t), t.start_pos, t.end_pos) for t in tokens]
        expected = [("B", "b", 1, 2), ("A", "a", 3, 4)] if swap else [("A", "a", 0, 1), ("B", "b", 4, 5)]
        assert actual == expected, (lexer, grammar, actual, expected)
        cases += 1
    assert cases == 108
    print("Literal and named terminal pairs:", cases, "correct, including positions")


def unary(Lark, UnexpectedInput, CollapseAmbiguities, count_derivations, partitions):
    forests = exact = explicit = 0
    caps = (0, 1, 2, 4, 8, 16, 32, 48, 49, 50, 51, 52, 64, 99, 100, 255, 512, 1_000_000)
    for lexer, outer in product(LEXERS, ("", "*", "+")):
        for cap in caps:
            bounds = [str(cap)] if not cap else [
                str(cap), f"0..{cap}", f"{cap // 2}..{cap}"
            ]
            for bound in dict.fromkeys(bounds):
                pattern = grouped("(A?)~" + bound, outer)
                grammar = 'start: ' + pattern + '\nA: "a"'
                forest = Lark(grammar, parser="earley", lexer=lexer, ambiguity="forest")
                trees = Lark(grammar, parser="earley", lexer=lexer, ambiguity="explicit")
                if cap == 1_000_000:
                    assert sum(len(r.expansion) for r in forest.rules) < 500
                sizes = list(range(7))
                if lexer == "basic" and outer == "" and 6 <= cap <= 64:
                    sizes.extend((cap - 1, cap, cap + 1))
                if lexer == "basic" and outer == "*" and bound == "0..50":
                    sizes.append(51)
                for n in sorted(set(sizes)):
                    word = "a" * n
                    if not outer:
                        expected = int(n <= cap)
                    elif cap:
                        expected = partitions(n, cap)
                    else:
                        expected = int(n == 0)
                    try:
                        actual, nodes = count_derivations(forest.parse(word))
                        forests += 1
                    except UnexpectedInput:
                        actual = 0
                    assert actual == expected, (lexer, pattern, n, actual, expected)
                    if outer == "*" and cap == 50 and n == 51:
                        assert expected == 2**50 - 1
                        print("51 letters, cap 50:", actual, "in", nodes, "nodes")
                    exact += 1
                    if n <= 4 and expected:
                        parses = CollapseAmbiguities().transform(trees.parse(word))
                        assert len(parses) == expected and all("".join(t.children) == word for t in parses)
                        explicit += 1
    assert (exact, forests, explicit) == (3295, 3130, 2223)
    print("Optional letter:", exact, "checks,", forests, "forests,", explicit, "explicit parses")


def mixed_paths(word, repeated):
    # For these short words the upper bound of 100 never binds.
    # Between letters one can always start a new slot. A strictly
    # increasing pair can also stay in the same slot. An outer * or +
    # permits a third choice, starting a new group of slots.
    assert len(word) <= 100
    return prod(1 + (a < b) + bool(repeated) for a, b in zip(word, word[1:]))


def mixed(Lark, CollapseAmbiguities, count_derivations):
    accepted = explicit = trees = 0
    for lexer, outer in product(LEXERS, ("", "*", "+")):
        grammar = "start: " + grouped(MIXED, outer) + RULES
        forest = Lark(grammar, parser="earley", lexer=lexer, ambiguity="forest")
        parser = Lark(grammar, parser="earley", lexer=lexer, ambiguity="explicit")
        assert sum(len(rule.expansion) for rule in forest.rules) < 300
        for size in range(6):
            for seq in product(LETTERS, repeat=size):
                word = "".join(seq)
                expected = mixed_paths(word, outer)
                actual, _ = count_derivations(forest.parse(word))
                assert actual == expected, (grammar, lexer, word, actual, expected)
                accepted += 1
                if size <= 3:
                    choices = CollapseAmbiguities().transform(parser.parse(word))
                    assert len(choices) == expected, (grammar, lexer, word, len(choices), expected)
                    for tree in choices:
                        assert [node.data for node in tree.children] == list(word)
                        assert all(node.children == [] for node in tree.children), (lexer, word, tree)
                    trees += len(choices)
                    explicit += 1
    assert (accepted, explicit, trees) == (12285, 765, 2823)
    print("Ordered blocks complete", accepted, "forests and", explicit, "explicit parses,", trees, "trees")


if __name__ == "__main__":
    main()
