#!/usr/bin/env python3
"""Generate the fixed-shape Level 4 recipe catalog from pinned source books."""

import argparse
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate_level3 import BASIS, BOOKS as LEVEL3_BOOKS, compile_schema, indexed_books, quoted
from generate_level3 import schema_fixtures, source

BOOKS = {
    "ACL2/levels/level4.lisp": "09ccceeeb997eab7bbcacce0607d0e93664ca838a8a82cac9ad5a0f79f1d124b",
    "ACL2/clauses/basic-bldrs.lisp": "9924f186deb762a3c1eff3560bc458d715660446a25594f0bbb312f38797fffd",
    "ACL2/clauses/aux-split-support.lisp": "8ed56d0c0b7c4560910d3000af39b1d92e6d582ae44593f476d3ce48a68980a7",
    "ACL2/clauses/if-lifting/casesplit-bldr.lisp": "b63dc1632b768e74cf7d53ae207fd7b1a1ea263c431a61399595408857b38cd8",
    "ACL2/clauses/update-clause-bldr.lisp": "7bb1cb15d636d90cb3236ab5cdc16d27eaaebfb100101dc7635cf6aa5fee4bbe",
    "ACL2/clauses/update-clause-iff-bldr.lisp": "7873ef40f17baedf7d568f7934062ea14cded8568621112bfcbc7ec1d90f70e4",
    "ACL2/rewrite/ccsteps.lisp": "37b0448054184950d940c490d8c825509db34b9c5b45da8940d8917fdc246e18",
    "ACL2/rewrite/evaluator-bldr.lisp": "83fe746ce5438912657f9e22411e0dade656e934aaf9bcac06f98f2204c62840",
    "ACL2/clauses/if-lifting/factor-bldr.lisp": "7d6df439778aaa499e4ac17205713d14827cd9811c72202ce4aaf3d2fedbc878",
}
MANUAL = {
    "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR",
    "CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR",
    "CLAUSE.OBVIOUS-TERM-BLDR",
    "BUILD.EQUAL-BY-ARGS",
    "BUILD.DISJOINED-EQUAL-BY-ARGS",
}
UNSUPPORTED = {
    "CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE",
    "RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1",
    "RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA2",
    "CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE",
}


def dispatcher(milawa):
    level = "ACL2/levels/level4.lisp"
    book, = indexed_books(milawa, {level: BOOKS[level]})
    definition = next(form for form in book if isinstance(form, list)
                      and form[:2] == ["DEFUND", "LEVEL4.STEP-OKP"])
    entries = definition[-1][-1][1:]
    if entries[-1] != ["T", ["LEVEL3.STEP-OKP", "X", "AXIOMS", "THMS", "ATBL"]]:
        raise ValueError("unexpected Level 4 fallback")
    table = []
    for test, call in entries[:-1]:
        name = test[2][1]
        if test != ["EQUAL", "METHOD", ["QUOTE", name]] or call[0] != name + "-OKP":
            raise ValueError(f"unexpected dispatch entry for {name}")
        table.append((name, call[1:]))
    names = {name for name, _ in table}
    if len(table) != 34 or len(names) != len(table) or not (MANUAL | UNSUPPORTED) <= names:
        raise ValueError("unexpected Level 4 branch inventory")
    return table


def fixed_shapes(milawa):
    definitions, names = source(milawa, BOOKS, "LEVEL4")
    return definitions, [name for name in names if name not in (MANUAL | UNSUPPORTED)]


def generate(milawa):
    table = dispatcher(milawa)
    definitions, fixed = fixed_shapes(milawa)
    # The two factor claims annotate the fixed else argument as bare c.
    # Their proof calls consume the explicit argument (? c) introduced by :from.
    factor = definitions["CLAUSE.FACTOR-BLDR-LEMMA-1"][":PROOF"]

    def bound_else(expr):
        if expr == "C":
            return ["?", "C"]
        if isinstance(expr, list):
            return list(map(bound_else, expr))
        return expr

    for ordinal in (7, 9):
        factor[ordinal][0] = bound_else(factor[ordinal][0])
    _, level3_names = source(milawa, LEVEL3_BOOKS)
    root = Path(__file__).resolve().parents[2]
    level2 = (root / "opt-in/milawa/Silmaril/Logic/Milawa/Level2/Rules/Defs.lean").read_text()
    leaves = BASIS | set(level3_names) | set(re.findall(r'⟨"([^"]+)"', level2))
    entries, active = {}, set()

    def visit(name):
        if name in leaves or name in entries:
            return
        if name in active:
            raise ValueError(f"recursive recipe dependency {name}")
        active.add(name)
        item, deps = compile_schema(name, definitions[name])
        for dependency in sorted(deps):
            visit(dependency)
        active.remove(name)
        entries[name] = item

    for name in fixed:
        visit(name)
    branches = ",\n".join(
        f"    ({quoted(name)}, [{', '.join(map(quoted, args))}])" for name, args in table)
    recipes = ",\n".join(entries.values())
    return f"""module

public import Silmaril.Logic.Milawa.Level3.Schema.Defs

/-! Source-derived dispatcher and fixed-shape recipes from `tools/milawa/generate_level4.py`. -/

public section

namespace Silmaril.Milawa.Level4

def dispatcher : List (String × List String) :=
  [
{branches}
  ]

def generatedSchemas : List Level3.Schema :=
  [
{recipes}
  ]

end Silmaril.Milawa.Level4
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milawa", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--fixtures", type=Path)
    args = parser.parse_args()
    try:
        args.output.write_text(generate(args.milawa), encoding="utf-8")
        if args.fixtures is not None:
            args.fixtures.write_text(schema_fixtures(*fixed_shapes(args.milawa)), encoding="ascii")
    except (KeyError, OSError, ValueError) as error:
        parser.exit(1, f"level4 recipes: {error}\n")


if __name__ == "__main__":
    main()
