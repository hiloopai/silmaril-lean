#!/usr/bin/env python3
"""Check the pinned logical SIB predicate and its generated ModR/M projections."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_logical_schema import signature
from check_status_accessors import NIL, ROOT, object_term, same
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-sib-predicate/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/Sib/Source.lean"
PIN = "450685604b4507cc04695f9eaff45ca30099ddbdb8003206babb4e50a08870bd"
DECLARATIONS = (
    ("X86-DECODE-SIB-P", 2, "predicate"),
    ("MODR/M->MOD$INLINE", 1, "modField"),
    ("MODR/M->R/M$INLINE", 1, "rmField"),
    ("MODR/M-FIX$INLINE", 1, "fixByte"),
)


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "SIB declaration count")
    for (spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = "X86ISA", spelling
        same(signature(sig, arity, [NIL] * arity, [NIL], NIL), identity, "SIB declaration identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), nodes[identity]["body_sha256"], f"translated body for {spelling}")


def generate(document):
    check(document)
    definitions = []
    for (_, _, lean), (sig, body) in zip(DECLARATIONS, document["definitions"], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(sig[0]))}
def {lean}Formals : List Name := {names(formals(sig[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    observations = [
        "  (" + ", ".join(map(object_term, row)) + ")" for row in document["observations"]
    ]
    samples = ",\n".join(observations)
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical SIB fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Sib.Source

open Standard Translated

{bodies}
def observations : List (Object × Object × Object × Object × Object × Object) := [
{samples}]

end Silmaril.Logic.ACL2.X86Run.WithStep.Sib.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "SIB fixture digest")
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
            (definitions, observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-sib-predicate", "sib-predicate.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN,
                            definitions=definitions, observations=observations)
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated SIB source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
