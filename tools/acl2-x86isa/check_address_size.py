#!/usr/bin/env python3
"""Check the pinned address-size selector, indexed reader and D projection."""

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
from check_status_accessors import (ROOT, TRUTH, call, field_default, functions, object_term,
                                    quote, same, sym)
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-address-size/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/AddressSize/Source.lean"
PIN = "221d6e5d6ce05fb0d383d067ea3ef968bd91152b73092aa3774a46ea0c0922c2"
KEY = sym("KEYWORD", "SEG-HIDDEN-ATTR")
DECLARATIONS = (
    ("X86ISA", "SELECT-ADDRESS-SIZE$INLINE", 3, "select"),
    ("X86ISA", "SEG-HIDDEN-ATTRI", 2, "segmentAttribute"),
    ("X86ISA", "SEG-HIDDEN-ATTRI$A", 2, "segmentAttributeA"),
    ("X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->D$INLINE", 1, "descriptorD"),
    ("X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX", 1, "descriptorFix"),
    ("COMMON-LISP", "=", 2, "numericEqual"),
)


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["schema_sha256"], schema.PIN, "pinned logical schema")
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["constants"], [0, 1], "64-bit mode and CS index")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "address-size declaration count")
    for (package, spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = package, spelling
        node = nodes[identity]
        same(schema.signature(sig, arity, node["stobjs_in"], node["stobjs_out"], node["stobj_function"]),
             identity, "address-size declaration identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"translated body for {spelling}")

    schema_data = schema.FIXTURE.read_bytes()
    schema.read_pinned(schema_data)
    field = next(row for row in json.loads(schema_data)["fields"] if row[1] == KEY)
    attrs = schema.props(field[0][1:])
    same((attrs["TYPE"], attrs["INITIALLY"]),
         ([sym("COMMON-LISP", "ARRAY"), [sym("COMMON-LISP", "UNSIGNED-BYTE"), 16], [6]], 0),
         "segment attribute schema")
    same([sig for sig, _ in rows[1:3]], field[4][:2], "generated segment attribute signatures")

    reader.pinned_rows()
    definitions = functions(json.loads(order.FIXTURE.read_bytes()))
    same(field_default(definitions, KEY), 0, "segment attribute record default")
    (field_formal, value), body = definitions["X86ISA", "X86-ELEM-P"]
    cases = order.field_cases(body, field_formal, TRUTH)
    same(cases["SEG-HIDDEN-ATTR"], call("ACL2:UNSIGNED-BYTE-P", quote(16), value),
         "segment attribute record predicate")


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
                             ("projection_observations", "projectionObservations", 2)):
        rows = document[key]
        same(all(len(row) == count for row in rows), True, f"complete {key}")
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        types = " × ".join(["Object"] * count)
        definitions.append(f"def {lean} : List ({types}) := [\n{samples}]\n")
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical address-size fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "address-size fixture digest")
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
            (definitions, constants, observations, projection_observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-address-size", "address-size.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN, schema_sha256=schema.PIN,
                            definitions=definitions, constants=constants, observations=observations,
                            projection_observations=projection_observations)
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated address-size source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
