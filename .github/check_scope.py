"""Measure the independent effects of two Lark changes on four source trees.

A fifth snapshot reproduces the earlier failure at the range threshold.

Each run imports one archived checkout. The workflow checks the token and
LALR digests between pairs, in addition to checking all totals and controls.
"""
import argparse
from pathlib import Path
import sys


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    cli.add_argument("case", choices=("upstream", "filtering", "repetition", "together", "previous"))
    args = cli.parse_args()
    if not __debug__:
        cli.error("Run with assertions enabled")
    root = args.root.resolve()
    sys.path[:0] = [str(root), str(Path(__file__).resolve().parent)]
    import lark
    import check_forests as forest
    import check_nested as nested
    import check_repetitions as direct
    import check_ranges as ranges

    assert Path(lark.__file__).resolve() == root / "lark" / "__init__.py"
    if args.case == "previous":
        print("Snapshot previous (before the range change)")
        ranges.check("previous", False)
        return

    original = args.case in ("upstream", "filtering")
    filtering = args.case in ("filtering", "together")
    print(f"Snapshot {args.case} (repetition fix = {not original}, filtering fix = {filtering})")

    # Master has 684 known visibility mismatches. They should change only
    # with the filtering proposal, never as a side effect of normalization.
    direct.check_visibility((0, 0) if filtering else (540, 144))
    ranges.check("original" if original else "revised", filtering)
    direct.check_lalr_stability()
    direct.check_counts(original)
    direct.check_equal_trees(original)
    forest.check(original)
    if not original:
        direct.check_positions()
        direct.check_shared_prefixes()
        direct.check_reconstruction()
        nested.check_counts(False)
        nested.check_width()
        if filtering:
            # This last check needs both features. It combines nested
            # groups with different token policies for the same terminal.
            nested.check_shapes()


if __name__ == "__main__":
    main()
