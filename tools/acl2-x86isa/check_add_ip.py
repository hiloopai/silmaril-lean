#!/usr/bin/env python3
"""Check the pinned logical pointer addition and its selected prerequisites."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_app_view_reader as reader
import check_closure_dependencies as closure
import check_logical_schema as schema
import check_object_order as order
import check_read_ip as read_ip
from check_status_accessors import (ROOT, TRUTH, call, field_default, functions, object_term,
                                    quote, same, sym)
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-add-ip/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/AddIp/Source.lean"
PIN = "4115b4c20db77d174c8865341142348fe771f90064ae0abdcf0cc51e316b9bd5"
KEY = sym("KEYWORD", "SEG-HIDDEN-LIMIT")
DECLARATIONS = (
    ("X86ISA", "ADD-TO-*IP$INLINE", 4, "add"),
    ("X86ISA", "CANONICAL-ADDRESS-P$INLINE", 1, "canonical"),
    ("X86ISA", "SEG-HIDDEN-LIMITI", 2, "segmentLimit"),
    ("X86ISA", "SEG-HIDDEN-LIMITI$A", 2, "segmentLimitA"),
    ("ACL2", "SIGNED-BYTE-P", 2, "signedByte"),
    ("ACL2", "INTEGER-RANGE-P", 3, "integerRange"),
    ("COMMON-LISP", "EXPT", 2, "expt"),
    ("ACL2", "ZIP", 1, "zip"),
    ("ACL2", "FIX", 1, "fix"),
)


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["read_ip_sha256"], read_ip.PIN, "pinned READ-*IP dependency")
    same(document["schema_sha256"], schema.PIN, "pinned logical schema")
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["constants"], [0, 1, 1, 48], "mode constants, CS index and canonical width")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "ADD-TO-*IP declaration count")
    for (package, spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = package, spelling
        node = nodes[identity]
        same(schema.signature(sig, arity, node["stobjs_in"], node["stobjs_out"], node["stobj_function"]),
             identity, "ADD-TO-*IP declaration identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"translated body for {spelling}")

    read_ip.read_pinned(read_ip.FIXTURE.read_bytes())
    schema_data = schema.FIXTURE.read_bytes()
    schema.read_pinned(schema_data)
    field = next(row for row in json.loads(schema_data)["fields"] if row[1] == KEY)
    attrs = schema.props(field[0][1:])
    same((attrs["TYPE"], attrs["INITIALLY"]),
         ([sym("COMMON-LISP", "ARRAY"), [sym("COMMON-LISP", "UNSIGNED-BYTE"), 32], [6]], 0),
         "segment limit schema")
    same([sig for sig, _ in rows[2:4]], field[4][:2], "generated segment limit signatures")
    reader.pinned_rows()
    definitions = functions(json.loads(order.FIXTURE.read_bytes()))
    same(field_default(definitions, KEY), 0, "segment limit record default")
    (field_formal, value), body = definitions["X86ISA", "X86-ELEM-P"]
    cases = order.field_cases(body, field_formal, TRUTH)
    same(cases["SEG-HIDDEN-LIMIT"], call("ACL2:UNSIGNED-BYTE-P", quote(32), value),
         "segment limit record predicate")


def generate(document):
    check(document)
    definitions = []
    for (_, _, _, lean), (sig, body) in zip(DECLARATIONS, document["definitions"], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(sig[0]))}
def {lean}Formals : List Name := {names(formals(sig[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    for key, lean, count in (("observations", "observations", 6),
                             ("canonical_observations", "canonicalObservations", 2)):
        rows = document[key]
        same(all(len(row) == count for row in rows), True, f"complete {key}")
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        types = " × ".join(["Object"] * count)
        definitions.append(f"def {lean} : List ({types}) := [\n{samples}]\n")
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical ADD-TO-*IP fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "ADD-TO-*IP fixture digest")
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
            (definitions, constants, observations, canonical_observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-add-ip", "add-ip.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN, read_ip_sha256=read_ip.PIN,
                            schema_sha256=schema.PIN, definitions=definitions, constants=constants,
                            observations=observations, canonical_observations=canonical_observations)
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated ADD-TO-*IP source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
