#!/usr/bin/env python3
"""Compile the fixed-shape Level 5 recipes from pinned Milawa books."""

import argparse
from pathlib import Path
import re

from generate_level3 import BASIS, compile_schema, indexed_books, quoted, schema_fixtures
from generate_level3 import source as level3_source
from generate_level4 import dispatcher as level4_dispatcher

BOOKS = {
    "ACL2/levels/level5.lisp": "0540f5cf5393c81c3a93b6e80717a01c83e73d174068a234202c6188966514ff",
    "ACL2/clauses/aux-split-support.lisp": "8ed56d0c0b7c4560910d3000af39b1d92e6d582ae44593f476d3ce48a68980a7",
    "ACL2/rewrite/traces/basic-if-lemmas.lisp": "6e8ae2a3e1a0a0b6fd43aef3a545ffb8b3082f0d7538f56199b90b09c0643de2",
    "ACL2/rewrite/traces/if-lemmas.lisp": "b327520c749df541daf55919db359db5dac666336967b586c3eb6d11be162137",
    "ACL2/rewrite/traces/urewrite-if-lemmas.lisp": "59efec67c96528c9da48703f153c39ff27af380cd04cdc0bd61eaeda71ec27ef",
    "ACL2/rewrite/traces/crewrite-if-lemmas.lisp": "cfe2e7296199f54b146cde7ee043b705d6c24936961e210febdd77fe2df90148",
    "ACL2/rewrite/traces/crewrite-if-lemmas2.lisp": "45548ba4cc830e1925fd446d66194c2894f12da7319f58d69f30d18c62e6362f",
}
MANUAL = {"BUILD.LAMBDA-PEQUAL-BY-ARGS", "BUILD.DISJOINED-LAMBDA-PEQUAL-BY-ARGS"}
UNSUPPORTED = {
    "RW.EQTRACE-BLDR", "RW.EQTRACE-CONTRADICTION-BLDR",
    "CLAUSE.UPDATE-CLAUSE-BLDR", "CLAUSE.UPDATE-CLAUSE-IFF-BLDR",
    "CLAUSE.DISJOINED-UPDATE-CLAUSE-BLDR",
}


def source(milawa):
    def declarations(book):
        for form in book:
            if isinstance(form, list) and form:
                if form[0] == "ENCAPSULATE":
                    yield from declarations(form[2:])
                else:
                    yield form

    definitions, table = {}, []
    for book in indexed_books(milawa, BOOKS):
        for form in declarations(book):
            if form[0] == "DEFDERIV":
                if form[1] in definitions:
                    raise ValueError(f"duplicate source rule {form[1]}")
                definitions[form[1]] = dict(zip(form[2::2], form[3::2], strict=True))
            if form[:2] == ["DEFUND", "LEVEL5.STEP-OKP"]:
                entries = form[-1][-1][1:]
                if entries[-1] != ["T", ["LEVEL4.STEP-OKP", "X", "AXIOMS", "THMS", "ATBL"]]:
                    raise ValueError("unexpected Level 5 fallback")
                for test, call in entries[:-1]:
                    name = test[2][1]
                    if test != ["EQUAL", "METHOD", ["QUOTE", name]] or call[0] != name + "-OKP":
                        raise ValueError(f"unexpected dispatch entry for {name}")
                    table.append((name, call[1:]))
    names = {name for name, _ in table}
    if len(table) != 25 or len(names) != len(table) or not (MANUAL | UNSUPPORTED) <= names:
        raise ValueError("unexpected Level 5 branch inventory")
    return definitions, table


def generate(milawa, definitions, table, fixed):
    _, level3 = level3_source(milawa)
    repo = Path(__file__).resolve().parents[2]
    level2 = (repo / "opt-in/milawa/Silmaril/Logic/Milawa/Level2/Rules/Defs.lean").read_text()
    leaves = BASIS | set(level3) | set(re.findall(r'⟨"([^"]+)"', level2))
    leaves |= {name for name, _ in level4_dispatcher(milawa)}
    entries, active = {}, set()

    def visit(name):
        if name in entries or (name in leaves and name not in fixed):
            return
        if name in active:
            raise ValueError(f"recursive recipe dependency {name}")
        active.add(name)
        item, dependencies = compile_schema(name, definitions[name])
        for dependency in sorted(dependencies):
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

/-! Source-derived dispatcher data and fixed-shape recipes. -/

public section

namespace Silmaril.Milawa.Level5

def dispatcher : List (String × List String) :=
  [
{branches}
  ]

def generatedSchemas : List Level3.Schema :=
  [
{recipes}
  ]

end Silmaril.Milawa.Level5
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milawa", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--fixtures", type=Path)
    args = parser.parse_args()
    try:
        definitions, table = source(args.milawa)
        fixed = [name for name, _ in table if name not in (MANUAL | UNSUPPORTED)]
        args.output.write_text(generate(args.milawa, definitions, table, fixed), encoding="utf-8")
        if args.fixtures:
            args.fixtures.write_text(schema_fixtures(definitions, fixed), encoding="ascii")
    except (KeyError, OSError, ValueError) as error:
        parser.exit(1, f"level5 recipes: {error}\n")


if __name__ == "__main__":
    main()
