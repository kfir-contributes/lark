"""Compare the optional-field grammar in lark-parser/lark#190 on two revisions.

Run each revision in a fresh interpreter. The checker reads a source tree
from the command line and reports a digest of the outputs, in mask order.
"""
import argparse
import hashlib
import io
import itertools
import string
import sys
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("source", type=Path)
cli.add_argument("--before", action="store_true", help="expect the original inlining policy")
args = cli.parse_args()
root = args.source.resolve()
sys.path.insert(0, str(root))

import lark
from lark import Lark, Tree, UnexpectedInput
from lark.load_grammar import SimplifyRule_Visitor
from lark.tools.standalone import gen_standalone

if not __debug__ or Path(lark.__file__).resolve() != root / "lark/__init__.py":
    raise RuntimeError("Enable assertions and select a checkout containing lark")


def masks(alphabet):
    for index in range(1 << len(alphabet)):
        yield "".join(ch for i, ch in enumerate(alphabet) if index & (1 << i))


def fingerprint(digest, data):
    digest.update(repr(data).encode("utf-8") + b"\n")


def twelve(parser):
    """Every subsequence must return precisely its named fields at their input offsets."""
    names = string.ascii_lowercase[:12]
    grammar = "start: " + " ".join(x + "?" for x in names)
    grammar += "".join(f'\n{x}: "{x.upper()}"' for x in names)
    p = Lark(grammar, parser=parser, propagate_positions=True)
    size = len(p.rules), sum(len(r.expansion) for r in p.rules)
    assert size == ((4108, 24588) if args.before else (46, 56)), size
    print("Named fields", parser, "rules", size[0], "symbols", size[1], flush=True)

    digest = hashlib.sha256()
    accepted = positions = rejected = 0
    for word in masks(names):
        result = p.parse(word.upper())
        assert result.data == "start"
        assert all(isinstance(x, Tree) and not x.children for x in result.children)
        fields = [(str(x.data), x.meta.start_pos, x.meta.end_pos) for x in result.children]
        assert fields == [(letter, i, i + 1) for i, letter in enumerate(word)]
        fingerprint(digest, fields)
        accepted += 1
        positions += len(fields)
    for i, first in enumerate(names):
        for second in names[: i + 1]:
            try:
                p.parse((first + second).upper())
            except UnexpectedInput:
                rejected += 1
            else:
                raise AssertionError((first, second))
    assert (accepted, positions, rejected) == (4096, 24576, 78)
    print("Digest", parser, accepted, positions, rejected, digest.hexdigest(), flush=True)


def guard_cases():
    """Observe default choices in contexts where changing the grammar could break ties."""
    names = "ABCDEFGHI"
    terminals = "".join(f'\n{x}: "{x.lower()}"' for x in names)

    def optional(letters):
        return " ".join(x + "?" for x in letters)

    two = "f: " + optional(names) + "\ng: " + optional("BCADEFGHI")
    inputs = ["a", "b", "c", "ab", "ac", "aa", "bc", "ba", "abc", "abb", "ii", "ai", "h", "fi", "i", ""]
    grammars = [
        "start: f g\n" + two,
        "start: f g | A\n" + two,
        "start: " + optional("xyzDEFGHI") + "\nx: A?\ny: A\nz: B",
        "start: " + optional("xyzDEFGHI") + "\nx: A\ny: B?\nz: B?",
    ]
    digest = hashlib.sha256()
    for g in grammars:
        p = Lark(g + terminals, parser="earley")
        for word in inputs:
            try:
                tree = p.parse(word)
            except UnexpectedInput:
                tree = None
            fingerprint(digest, tree)
    print("Digest nested", len(grammars) * len(inputs), digest.hexdigest(), flush=True)

    repeated = '!start: "a"? "b"? "c"? "d"? "e"? "f"? "g"? "h"? "a"?'
    p = Lark(repeated, parser="earley", ambiguity="explicit")
    assert p.parse("a") == Tree("start", ["a"])
    assert p.parse("aba") == Tree("start", ["a", "b", "a"])

    variable = "start: " + optional(names) + "\nA: /a+/\nB: \"a\""
    variable += "".join(f'\n{x}: "{x.lower()}"' for x in names[2:])
    p = Lark(variable, parser="earley", lexer="dynamic_complete")
    digest = hashlib.sha256()
    for word in ("a", "aa", "aaa", "ac", "aac", "aaac"):
        fingerprint(digest, p.parse(word))
    print("Digest variable", 6, digest.hexdigest(), flush=True)


def wide_fields():
    """Bound simplification before exercising examples too large to inline."""
    calls = 0
    simplify = SimplifyRule_Visitor.expansion

    def limited(self, tree):
        nonlocal calls
        calls += 1
        if calls > 25000:
            raise AssertionError("Grammar expanded unexpectedly")
        return simplify(self, tree)

    SimplifyRule_Visitor.expansion = limited
    try:
        for n, parser, style in itertools.product((9, 12, 26, 64), ("lalr", "earley"), ("?", "[]")):
            names = [f"T{i}" for i in range(n)]
            alphabet = "".join(chr(0x4E00 + i) for i in range(n))
            fields = [name + "?" if style == "?" else f"[{name}]" for name in names]
            grammar = "start: " + " ".join(fields)
            grammar += "".join(f'\n{name}: "{ch}"' for name, ch in zip(names, alphabet))
            p = Lark(grammar, parser=parser, maybe_placeholders=True, propagate_positions=True)
            assert len(p.rules) == 3 * n - 2
            programs = [p]
            if parser == "lalr":
                buf = io.BytesIO()
                p.save(buf)
                buf.seek(0)
                programs.append(Lark.load(buf))
                if n == 12:
                    output = io.StringIO()
                    gen_standalone(p, out=output)
                    namespace = {}
                    exec(output.getvalue(), namespace)
                    programs.append(namespace["Lark_StandAlone"]())
            for word in ("", alphabet[:1], alphabet[-1:], alphabet[::2], alphabet[1::2], alphabet):
                expected = list(word) if style == "?" else [x if x in word else None for x in alphabet]
                for program in programs:
                    result = program.parse(word)
                    assert result.children == expected
                    if word:
                        assert result.meta.start_pos == 0 and result.meta.end_pos == len(word)
            slots = sum(len(rule.options.empty_indices) for rule in p.rules)
            print("Width", n, parser, style, "rules", len(p.rules), "placeholder mask entries", slots)
        print("Simplifier visits across wide examples", calls)
    finally:
        SimplifyRule_Visitor.expansion = simplify


def late_tokens():
    """Distinct literal declarations need not stay distinct during lexing."""
    import re
    from lark.lexer import PatternRE
    from lark.visitors import CollapseAmbiguities

    names = "ABCDEFGHI"
    sequence = "start: " + " ".join(x + "?" for x in names)
    tail = "".join(f'\n{x}: "{x.lower()}"' for x in names[2:])

    def edit(token):
        if token.name == "A":
            token.pattern = PatternRE("a+")

    cases = [
        ('\nA: "x"\nB: "a"', {"edit_terminals": edit}),
        ('\nA: "a"\nB: "A"', {"g_regex_flags": re.IGNORECASE}),
        ('\nA: "a"\nB: "b"\n%ignore A', {}),
    ]
    digest = hashlib.sha256()
    total = 0
    for head, settings in cases:
        grammar = sequence + head + tail
        for lexer in ("dynamic", "dynamic_complete"):
            resolved = Lark(grammar, parser="earley", lexer=lexer, **settings)
            explicit = Lark(grammar, parser="earley", lexer=lexer, ambiguity="explicit", **settings)
            assert len(resolved.rules) == len(explicit.rules) == 512
            for text in ("", "a", "aa", "aaa", "ac", "aac", "aaci", "abc"):
                try:
                    one = resolved.parse(text)
                except UnexpectedInput:
                    try:
                        explicit.parse(text)
                    except UnexpectedInput:
                        fingerprint(digest, None)
                    else:
                        raise AssertionError(text)
                else:
                    choices = CollapseAmbiguities().transform(explicit.parse(text))

                    def tokens(t):
                        return [(x.type, str(x), x.start_pos, x.end_pos) for x in t.children]

                    fingerprint(digest, (tokens(one), sorted(map(tokens, choices))))
                total += 1
    forest = Lark(sequence + '\nA: "a"\nB: "b"' + tail, parser="earley", ambiguity="forest")
    assert len(forest.rules) == 512
    assert forest.parse("ab").end == 2
    assert total == 48
    print("Digest lexer", total, digest.hexdigest(), flush=True)


def mixed_fields():
    """Use a mandatory prefix, middle and suffix. Bracket fields leave holes."""
    symbols = "ABCDEFGHI"
    grammar = 'start: "[" [A] [B] [C] ":" D? E? F? [G] [H] [I] "]" -> row'
    grammar += "".join(f'\n{x}: "{x.lower()}"' for x in symbols)
    for parser in ("lalr", "earley", "cyk"):
        p = Lark(grammar, parser=parser, maybe_placeholders=True)
        assert len(p.rules) == (512 if args.before else 20)
        digest = hashlib.sha256()
        total = 0
        for word in masks(symbols.lower()):
            # Hold the slower reference CYK check to a sample.
            if parser == "cyk" and word not in ("", "b", "bi", "ei", "aefg", "abcdefghi"):
                continue
            first = "".join(ch for ch in word if ch < "d")
            text = "[" + first + ":" + word[len(first):] + "]"
            row = p.parse(text)
            expected = [ch if ch in word else None for ch in "abc"]
            expected.extend(ch for ch in "def" if ch in word)
            expected.extend(ch if ch in word else None for ch in "ghi")
            assert row.data == "row" and row.children == expected
            fingerprint(digest, [None if x is None else (x.type, str(x)) for x in row.children])
            total += 1
        assert total == (6 if parser == "cyk" else 512)
        print("Digest mixed", parser, total, digest.hexdigest(), flush=True)


if __name__ == "__main__":
    for algorithm in ("lalr", "earley"):
        twelve(algorithm)
    guard_cases()
    late_tokens()
    mixed_fields()
    if not args.before:
        wide_fields()
