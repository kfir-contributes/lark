"""Count derivations in an Earley parse forest without enumerating its trees.

Run with Python 3.10 or later and a path containing the Lark library. Use
--baseline for the original revision with cyclic repetition rules.
"""
import argparse
import sys
from graphlib import CycleError, TopologicalSorter
from math import comb, prod
from pathlib import Path


def count_derivations(root):
    """Return the number of derivations and graph size, raising on a cycle."""
    from lark.parsers.earley_forest import PackedNode, SymbolNode, TokenNode

    # Different positions may hold equal tokens. Index by object identity
    # and keep the nodes alive until the traversal finishes.
    nodes = {}
    edges = {}
    todo = [root]
    while todo:
        node = todo.pop()
        key = id(node)
        if key in nodes:
            continue
        nodes[key] = node
        children = () if isinstance(node, TokenNode) else node.children
        edges[key] = tuple(map(id, children))
        todo.extend(children)

    counts = {}
    for key in TopologicalSorter(edges).static_order():
        node = nodes[key]
        choices = (counts[child] for child in edges[key])
        if isinstance(node, SymbolNode):
            # Choose one of the productions of this symbol.
            counts[key] = sum(choices)
        else:
            # Choose a derivation for every child. A token or an empty
            # production has no children and contributes one choice.
            assert isinstance(node, (PackedNode, TokenNode))
            counts[key] = prod(choices)
    return counts[id(root)], len(nodes)


def tilings(n):
    """A run of n letters can end in either a single letter or a pair."""
    a, b = 1, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def examples(n):
    """Yield expression, input, expected count, and whether it is a control."""
    text = "a" * n
    yield "(a?)*", text, 1, False
    yield "(/a/?)*", text, 1, False
    yield "(_left | _right | )*", text, 2 ** n, False
    yield "(_left | _right)*", text, 2 ** n, True
    yield "((A | A A)?)+", text, tilings(n), False
    # Consecutive pairs can each be read as 'ab' or as 'a' then 'b'.
    yield "(A? B?)*", "ab" * n, 2 ** n, False
    if n <= 32:
        # Adjacent groups allow every split, including empty groups.
        yield "(A?)* (A?)*", text, n + 1, False
        yield "(A?)* (A?)* (A?)*", text, comb(n + 2, 2), False
        # Requiring one extra letter per group gives the same count.
        yield "A+ A+ A+", text + "aaa", comb(n + 2, 2), True


def check(baseline):
    from lark import Lark
    from lark.visitors import CollapseAmbiguities

    rules = """
        A: "a"
        B: "b"
        a: A
        _left: A
        _right: A
    """
    cycles = exact = controls = expanded = 0
    for lexer in ("basic", "dynamic", "dynamic_complete"):
        parsers = {}
        for n in (*range(13), 17, 25, 32, 64, 128, 257, 512, 1024):
            for expr, text, expected, control in examples(n):
                if expr not in parsers:
                    parsers[expr] = [
                        Lark(f"start: {expr}\n{rules}", parser="earley", lexer=lexer, ambiguity=mode)
                        for mode in ("forest", "explicit")
                    ]
                forest, explicit = parsers[expr]
                root = forest.parse(text)
                if baseline and not control:
                    try:
                        count_derivations(root)
                    except CycleError:
                        cycles += 1
                        continue
                    raise AssertionError(("Expected the original cycle", lexer, expr, n))

                count, size = count_derivations(root)
                assert count == expected, (lexer, expr, n, count, expected)
                if control:
                    controls += 1
                else:
                    exact += 1
                if n <= 6:
                    trees = CollapseAmbiguities().transform(explicit.parse(text))
                    assert count == len(trees), (lexer, expr, n, count, len(trees))
                    expanded += 1
                if n == 1024 and expr == "(_left | _right | )*":
                    print(f"{lexer}: 2^1024 derivations in {size} nodes")

    print(f"Cyclic: {cycles}. Exact: {exact}. Controls: {controls}. Explicit checks: {expanded}.")
    assert controls == 111
    assert (cycles, exact, expanded) == ((411, 0, 42) if baseline else (0, 411, 189))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    cli.add_argument("--baseline", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        cli.error("Run with Python assertions enabled")
    root = args.root.resolve()
    sys.path.insert(0, str(root))
    import lark

    assert Path(lark.__file__).resolve() == root / "lark" / "__init__.py"
    check(args.baseline)


if __name__ == "__main__":
    main()
