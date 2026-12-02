#!/usr/bin/env python3
"""Reproduce the pinned fault-record recognizers and their Lean fixture."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_logical_schema import signature
from check_status_accessors import NIL, ROOT, TRUTH, object_term, same
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-fault-classification/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/FaultClassification/Source.lean"
PIN = "858343154e0a7ffda9c72818979594e61fcac5ec02ee7d3d32e1a695c6a1a670"
DECLARATIONS = (
    ("X86ISA", "PAGE-FAULT-P", "page", 1),
    ("X86ISA", "GENERAL-INTERRUPT-P", "interrupt", 1),
    ("ACL2", "TRUE-LISTP", "trueList", 1),
    ("ACL2", "LEN", "len", 1),
    ("ACL2", "UNSIGNED-BYTE-P", "unsignedByte", 2),
    ("ACL2", "SIGNED-BYTE-P", "signedByte", 2),
    ("ACL2", "INTEGER-RANGE-P", "integerRange", 3),
)


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    same(document["address_width"], 48, "pinned address size")
    nodes = {symbol(node["id"]): node for node in graph["declarations"]}
    declarations = []
    for (package, spelling, lean, arity), (sig, body) in zip(
            DECLARATIONS, document["definitions"], strict=True):
        identity = package, spelling
        node = nodes[identity]
        same(signature(sig, arity, [NIL] * arity, [NIL], NIL), identity, f"{spelling} signature")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{spelling} translated body")
        declarations.append(f"def {lean}Name : Name := {name(identity)}\n"
                            f"def {lean}Formals : List Name := {names(formals(sig[2]))}\n"
                            f"def {lean} : Raw :=\n  {term(body)}\n")

    cases = document["observations"]
    same(bool(cases) and all(len(row) == 3 and all(x in (NIL, TRUTH) for x in row[1:])
                              for row in cases), True, "Boolean native observations")
    rows = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in cases)
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned fault-classification fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Source

open Standard Translated

{bodies}
def observations : List (Object × Object × Object) := [
{rows}]

end Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "fault-classification fixture digest")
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
            (definitions, width, observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-fault-classification", "fault-classification.lisp")
            document = dict(book_sha256=book, closure_sha256=closure.PIN,
                            definitions=definitions, address_width=width, observations=observations)
            generate(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated fault-classification source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
