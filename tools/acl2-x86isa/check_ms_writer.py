#!/usr/bin/env python3
"""Match the public MS writer and the selected native element-fix arm."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_app_view_reader as reader
import check_logical_schema as schema
import check_object_order as order
from check_status_accessors import NIL, ROOT, TRUTH, call, field_default, functions, object_term, quote, same, sym
from check_step import name, names, term
from check_x86_run import formals
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-logical-schema/ms-writer-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/MsWriter/Source.lean"
PIN = "946440215461546793ff85c794a6ca3e8a4d3c09230eed4078557b77a8e6bef5"
KEY = sym("KEYWORD", "MS")


def check(document):
    same(document["schema_sha256"], schema.PIN, "logical schema pin")
    fixture = schema.FIXTURE.read_bytes()
    schema.read_pinned(fixture)
    snapshot = json.loads(fixture)
    same(document["book_sha256"], snapshot["book_sha256"], "certified machine book digest")
    field = next(row for row in snapshot["fields"] if row[1] == KEY)
    props = schema.props(field[0][1:])
    same((props["TYPE"], props["INITIALLY"]), (TRUTH, NIL), "MS field type and default")
    reader.pinned_rows()
    same(field_default(functions(json.loads(order.FIXTURE.read_bytes())), KEY),
         NIL, "persistent MS default")
    public, logical = document["definitions"]
    same([row[0] for row in (public, logical)], field[5][:2], "MS writer signatures")
    same(public[1], [logical[0][0], *public[0][2]], "public MS writer body")
    same(logical[1], call("X86ISA:XW", quote(KEY), quote(NIL), *logical[0][2]), "logical MS writer body")
    same([public[2], logical[2]], [quote(TRUTH), quote(TRUTH)], "MS writer guards")
    fix_sig, first_arm = document["fix_first_arm"]
    actual = schema.signature(fix_sig, 2, [NIL, NIL], [NIL], NIL)
    same(actual, ("X86ISA", "X86-ELEM-FIX"), "MS fix dispatcher")
    key, value = fix_sig[2]
    same(first_arm, [sym("COMMON-LISP", "IF"), call("EQL", key, quote(KEY)), value],
         "first element-fix arm for MS")
    return public, logical, value


def generate(document):
    public, logical, fix_value = check(document)
    lowered = []
    for lean, (signature, body, _) in zip(("write", "writeA"), (public, logical), strict=True):
        args = formals(signature[2])
        lowered.append(f"""def {lean}Name : Name := {name(signature[0][1:])}
def {lean}Formals : List Name := {names(args)}
def {lean} : Raw :=
  {term(body)}
""")
    lowered.append(f"""def fixFormals : List Name := {names(formals([fix_value]))}
def fixCase : Raw := {term(fix_value)}
""")
    samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in document["samples"])
    return """-- Generated from the pinned MS writer fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.MsWriter.Source

open Standard Translated

""" + "\n".join(lowered) + f"""
def observations : List (Object × Object × Object) := [
{samples}]

end Silmaril.Logic.ACL2.X86Run.Status.MsWriter.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "MS writer fixture digest")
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
            native, book_hash = read_world(args.checkout, args.emit.with_suffix(".export.log"),
                                           "c3-export-ms-writer", "boolean-readers.lisp")
            document = dict(book_sha256=book_hash, schema_sha256=schema.PIN)
            document.update(zip(("definitions", "fix_first_arm", "samples"), native, strict=True))
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated MS writer source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
