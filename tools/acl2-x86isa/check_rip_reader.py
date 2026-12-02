#!/usr/bin/env python3
"""Check the pinned RIP reader, signed field type and selected fix path."""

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
from check_status_accessors import (NIL, ROOT, TRUTH, call, field_default, functions,
                                    object_term, quote, same, sym)
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-logical-schema/rip-reader-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/Rip/Source.lean"
PIN = "5556923bdd446d6f8496b7c7a2fddfebb4584c231fcd64be7ddfb97cf9f0c2be"
KEY = sym("KEYWORD", "RIP")
DECLARATIONS = (("X86ISA", "RIP", "read"), ("X86ISA", "RIP$A", "readA"),
                ("ACL2", "LOGEXT", "logext"), ("ACL2", "LOGAPP", "logapp"),
                ("ACL2", "IFIX", "ifix"), ("COMMON-LISP", "LOGBITP", None),
                ("ACL2", "SIGNED-BYTE-P", None), ("ACL2", "INTEGER-RANGE-P", None))


def check(document):
    schema_data = schema.FIXTURE.read_bytes()
    schema.read_pinned(schema_data)
    snapshot = json.loads(schema_data)
    same(document["schema_sha256"], schema.PIN, "logical schema pin")
    same(document["closure_sha256"], closure.PIN, "logical closure pin")
    same(document["book_sha256"], snapshot["book_sha256"], "certified machine book digest")
    field = next(row for row in snapshot["fields"] if row[1] == KEY)
    attrs = schema.props(field[0][1:])
    width = 48
    same((attrs["TYPE"], attrs["INITIALLY"]),
         ([sym("COMMON-LISP", "SIGNED-BYTE"), width], 0), "signed RIP type and initializer")
    reader.pinned_rows()
    definitions = functions(json.loads(order.FIXTURE.read_bytes()))
    same(field_default(definitions, KEY), 0, "persistent RIP default")
    (field_formal, value_formal), body = definitions["X86ISA", "X86-ELEM-P"]
    branches = order.field_cases(body, field_formal, TRUTH)
    same(branches["RIP"], call("ACL2:SIGNED-BYTE-P", quote(width), value_formal),
         "persistent RIP predicate")
    rows = document["definitions"]
    same([symbol(row[0][0]) for row in rows], [(pkg, spelling) for pkg, spelling, _ in DECLARATIONS],
         "RIP declaration identities")
    public, logical, *_ = rows
    same([public[0], logical[0]], field[4][:2], "RIP signatures")
    same(public[1], [logical[0][0], *public[0][2]], "public RIP body")
    same(logical[1], call("X86ISA:XR", quote(KEY), quote(NIL), *logical[0][2]), "logical RIP body")
    # Match full bodies and lexical formal order against the independently pinned closure.
    nodes = {symbol(row["id"]): row for row in closure.read_graph(closure.FIXTURE.read_bytes())["declarations"]}
    for signature, body, _ in rows:
        ident = symbol(signature[0])
        node = nodes[ident]
        same(schema.signature(signature, node["arity"]), ident, f"signature for {ident}")
        digest = sha256(json.dumps([signature[2], body], separators=(",", ":")).encode()).hexdigest()
        same(digest, node["body_sha256"], f"pinned translated body for {ident}")
    fix_sig, selector, fix = document["fix"]
    same(schema.signature(fix_sig, 2, [NIL, NIL], [NIL], NIL), ("X86ISA", "X86-ELEM-FIX"), "RIP fix dispatcher")
    key, value = fix_sig[2]
    same(selector, call("EQL", key, quote(KEY)), "RIP fix selector")
    same(fix, call("ACL2:LOGEXT", quote(width), call("ACL2:IFIX", value)), "RIP fix body")
    same(attrs["FIX"], call("ACL2:LOGEXT", width, call("ACL2:IFIX", value)), "RIP schema fix")
    return rows, value, fix


def generate(document):
    rows, fix_value, fix = check(document)
    bodies = []
    for (_, _, lean), (signature, body, _) in zip(DECLARATIONS, rows, strict=True):
        if lean is None:
            continue
        bodies.append(f"""def {lean}Name : Name := {name(symbol(signature[0]))}
def {lean}Formals : List Name := {names(formals(signature[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    bodies.append(f"""def fixFormals : List Name := {names(formals([fix_value]))}
def fixCase : Raw :=
  {term(fix)}
""")
    for key, typ in (("read_samples", "Object × Object"), ("fix_samples", "Object × Object × Object")):
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in document[key])
        lean = "readObservations" if key == "read_samples" else "fixObservations"
        bodies.append(f"def {lean} : List ({typ}) := [\n{samples}]\n")
    return """-- Generated from the pinned RIP reader and fix fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Rip.Source

open Standard Translated

""" + "\n".join(bodies) + "\nend Silmaril.Logic.ACL2.X86Run.Status.Rip.Source\n"


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "RIP reader fixture digest")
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
            rows, book_hash = read_world(args.checkout, args.emit.with_suffix(".export.log"),
                                          "c3-export-rip-reader", "boolean-readers.lisp")
            document = dict(book_sha256=book_hash, schema_sha256=schema.PIN, closure_sha256=closure.PIN)
            document.update(zip(("definitions", "fix", "read_samples", "fix_samples"), rows, strict=True))
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated RIP source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
