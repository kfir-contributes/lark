"""Check bounded groups on both sides of Lark's compact expansion threshold."""

from graphlib import CycleError
from hashlib import sha256
from itertools import product
from json import dumps

from lark import Lark, UnexpectedInput
from lark.visitors import CollapseAmbiguities

from check_forests import count_derivations


LEXERS = ("basic", "dynamic", "dynamic_complete")
CAPS = (1, 2, 3, 7, 17, 48, 49, 50, 51, 52, 63, 100, 255, 512, 1_000_000)


def partitions(length, cap):
    # Classify a grouping by the size of its last nonempty block.
    ways = [1]
    for _ in range(length):
        ways.append(sum(ways[-cap:]))
    return ways[-1]


def check_counts(version):
    """The original cycles for every cap. The first patch misses the compact form."""
    exact = cycles = explicit = 0
    for cap, op, lexer in product(CAPS, "*+", LEXERS):
        grammar = f'start: (A~0..{cap}){op}\nA: "a"'
        forest = Lark(grammar, parser="earley", lexer=lexer, ambiguity="forest")
        tree = Lark(grammar, parser="earley", lexer=lexer, ambiguity="explicit")
        expect_cycle = version == "original" or (version == "previous" and cap >= 50)
        sizes = [*range(8), 10, 13]
        if lexer == "basic" and op == "*" and cap in (49, 50, 51, 1_000_000):
            sizes.append(51)
        for n in sizes:
            word = "a" * n
            expected = partitions(n, cap)
            try:
                count, nodes = count_derivations(forest.parse(word))
            except CycleError:
                assert expect_cycle, (cap, n, op, lexer)
                cycles += 1
                continue
            assert not expect_cycle, (cap, n, op, lexer)
            assert count == expected, (cap, n, op, lexer, count, expected)
            exact += 1
            if n == 51:
                print(f"Length 51, cap {cap}: {count} partitions in {nodes} nodes")
                if cap == 50:
                    assert count == 2**50 - 1
            if n <= 5:
                trees = CollapseAmbiguities().transform(tree.parse(word))
                assert len(trees) == expected and all("".join(t.children) == word for t in trees)
                explicit += 1

        if cap == 1_000_000 and lexer == "basic" and op == "*":
            width = sum(len(r.expansion) for r in forest.rules)
            assert width < 500
            print(f"Million-copy bound: {len(forest.rules)} productions, {width} symbols")

    totals = {"original": (0, 904, 0), "previous": (421, 483, 252), "revised": (904, 0, 540)}
    assert (exact, cycles, explicit) == totals[version], (exact, cycles, explicit)
    print(f"Range counts: {exact} exact, {cycles} cycles, {explicit} explicit checks")


def check_controls():
    """Preserve both labels at zero length and enforce standalone upper bounds."""
    checked = 0
    for cap, lexer in product((50, 51, 63, 100, 255, 1_000_000), LEXERS):
        grammar = f'start: A~0..{cap} -> left\n     | B~0..{cap} -> right\nA: "a"\nB: "b"'
        parser = Lark(grammar, parser="earley", lexer=lexer, ambiguity="explicit")
        alternatives = CollapseAmbiguities().transform(parser.parse(""))
        assert sorted(t.data for t in alternatives) == ["left", "right"]
        checked += 1
        if cap <= 100:
            for letter, label in (("a", "left"), ("b", "right")):
                result = parser.parse(letter * cap)
                assert result.data == label and "".join(result.children) == letter * cap
                try:
                    parser.parse(letter * (cap + 1))
                except UnexpectedInput:
                    checked += 2
                else:
                    raise AssertionError((cap, letter, "upper bound lost"))
    assert checked == 66
    print(f"Standalone range controls: {checked}")


def check_tokens(filtering):
    """Changing how 0..n repeats must not change a different rule's output."""
    symbols = ("A", '"a"')
    pairs = ((50, 50), (50, 49), (50, 51), (51, 50), (70, 70), (100, 100), (100, 99))
    patterns = (("({})*", "{}"), ("{}", "({})+"), ("{}", "{}"))
    outcomes = []
    mismatches = 0
    for (m, n), lo, hi, (x, y), side, reverse in product(
        pairs, (0, 1), (0, 1), patterns, (0, 1), (False, True)
    ):
        left = "left: " + x.format(f"{symbols[side]}~{lo}..{m}")
        right = "right: " + y.format(f"{symbols[1 - side]}~{hi}..{n}")
        rules = (right, left) if reverse else (left, right)
        grammar = 'start: left "-" right\nA: "a"\n' + "\n".join(rules)
        parser = Lark(grammar, parser="earley", lexer="basic", propagate_positions=True)
        result = parser.parse("aa-aa")
        children = tuple("".join(t.children) for t in result.children)
        expected = ("aa", "") if side == 0 else ("", "aa")
        mismatches += children != expected
        positions = [[(t.type, str(t), t.start_pos, t.end_pos) for t in child.children]
                     for child in result.children]
        outcomes.append((grammar, positions))

    assert len(outcomes) == 336 and mismatches == (0 if filtering else 144), mismatches
    digest = sha256(dumps(outcomes, separators=(",", ":")).encode()).hexdigest()
    print(f"Range visibility: {mismatches} mismatches in {len(outcomes)}")
    print("Range token outcomes:", digest)


def check(version, filtering):
    check_counts(version)
    check_controls()
    check_tokens(filtering)
