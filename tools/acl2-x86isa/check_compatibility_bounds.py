#!/usr/bin/env python3
"""Check the certified segment bounds and the compatibility continuation of EA-TO-LA."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_long_mode_candidate as wide
from check_logical_schema import signature
from check_status_accessors import ROOT, object_term, same
from check_step import names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-compatibility-bounds/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/CompatibilityBounds/Source.lean"
PIN = "bd68baf98e73a58e4e088260ad8ecf69e5adba5ea699828469740d4aa482452b"
BOUNDS = "SEGMENT-BASE-AND-BOUNDS$INLINE"
DECLARATIONS = (
    (BOUNDS, "bounds"),
    ("SEG-HIDDEN-BASEI", "segmentBase"),
    ("SEG-HIDDEN-BASEI$A", "segmentBaseA"),
    ("DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->D/B$INLINE", "descriptorDB"),
    ("DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->E$INLINE", "descriptorE"),
    ("DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX", "descriptorFix"),
)


def project_continuation(sig, raw):
    wide.interval.compatibility_continuation(sig, raw)
    return sig[2], raw[3][2][3]


def generate(document):
    parent = wide.interval.read_pinned(wide.interval.FIXTURE.read_bytes())
    same(wide.interval.generate(parent), wide.interval.SOURCE.read_text(encoding="utf-8"),
         "generated compatibility continuation body")
    same(document["parent_sha256"], wide.interval.PIN, "pinned EA-TO-LA source")
    same(document["book_sha256"], parent["book_sha256"], "certified machine book digest")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    declarations = []

    def emit(lean, scope, raw):
        return f"def {lean}Formals : List Name := {names(formals(scope))}\ndef {lean} : Raw :=\n  {term(raw)}\n"

    scope, continuation = project_continuation(*parent["definitions"][0])
    binder, *args = continuation
    # Reuse the existing generated lambda body after checking the source projection.
    first = names(formals(binder[1]))
    actuals = ",\n      ".join(term(arg, indent="        ") for arg in args)
    declarations.append(
        f"def continuationFormals : List Name := {names(formals(scope))}\n"
        f"def continuation : Raw :=\n"
        f"  .lambda {first} SegmentInterval.Source.continuation\n"
        f"    (RawArgs.ofList [\n      {actuals}])\n"
    )
    for (name, lean), (sig, raw) in zip(DECLARATIONS, document["definitions"], strict=True):
        identity = ("X86ISA", name)
        node = nodes[identity]
        same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                       node["stobj_function"]), identity, "declaration signature")
        encoded = json.dumps([sig[2], raw], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{name} translated body")
        if lean == "bounds":
            published = wide.read_pinned(wide.FIXTURE.read_bytes())["definitions"][0]
            same([sig, raw], published, "pinned mode-zero bounds source")
        declarations.append(emit(lean, sig[2], raw))

    for lean, arity in (("boundsCases", 4), ("continuationCases", 5)):
        rows = document[lean]
        same(bool(rows) and all(len(row) == arity for row in rows), True, f"{lean} result rows")
        cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        declarations.append(f"def {lean} : List ({' × '.join(['Object'] * arity)}) := [\n{cases}]\n")
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned segment-bounds fixture.
module

public import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "compatibility bounds fixture digest")
    return json.loads(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--emit-lean", type=Path)
    args = parser.parse_args()
    if bool(args.checkout) != bool(args.emit):
        parser.error("--checkout and --emit are required together")
    try:
        if args.checkout:
            (rows, bounds, continuations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-compatibility-bounds", "compatibility-bounds.lisp")
            parent, *definitions = rows
            pinned = wide.interval.read_pinned(wide.interval.FIXTURE.read_bytes())
            same(parent, pinned["definitions"][0], "native EA-TO-LA source")
            document = dict(book_sha256=book, parent_sha256=wide.interval.PIN,
                            definitions=definitions, boundsCases=bounds, continuationCases=continuations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated segment-bounds source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
