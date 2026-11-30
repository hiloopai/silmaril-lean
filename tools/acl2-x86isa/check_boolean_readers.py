#!/usr/bin/env python3
"""Pin two persistent Boolean scalar readers and their writer fix branches."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_app_view as app_view
import check_app_view_reader as reader
import check_logical_schema as schema
import check_object_order as order
from check_status_accessors import NIL, ROOT, TRUTH, call, field_default, functions, object_term, quote, same, sym
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-logical-schema/boolean-readers-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/BooleanReaders/Source.lean"
PIN = "6377935034da5195c87008ee0c5166ddfc584f830749b374187eda80853c8b22"
READERS = (("ENABLE-PERIPHERALS", "enablePeripherals"), ("HANDLE-EXCEPTIONS", "handleExceptions"))


def check_method(row, expected, body, writer=False):
    signature, translated, guard = row
    same(signature, expected, f"signature for {symbol(expected[0])}")
    same(translated, body(*signature[2]), f"logical body for {symbol(expected[0])}")
    same(guard, call("ACL2:BOOLEANP", signature[2][0]) if writer else quote(TRUTH),
         f"guard for {symbol(expected[0])}")


def check_field(data, field, spelling, defaults):
    key, exported_read, exported_write, bodies, fix = data
    same(symbol(key), ("KEYWORD", spelling), "reader field identity")
    attrs = schema.props(field[0][1:])
    same(attrs["TYPE"], [sym("COMMON-LISP", "SATISFIES"), sym("ACL2", "BOOLEANP")], "Boolean scalar type")
    same(attrs["INITIALLY"], TRUTH, "schema initializer")
    same(field_default(defaults, key), TRUTH, "persistent field default")
    same(attrs["FIX"], call("ACL2:BOOL-FIX", sym("ACL2", "X")), "schema Boolean fix")
    read, write = field[4:6]
    same(exported_read, [row[0] for row in read], "reader DEFABSSTOBJ tuple")
    same(exported_write, [row[0] for row in write], "writer DEFABSSTOBJ tuple")
    public, logical, public_writer, logical_writer = bodies
    check_method(public, read[0], lambda state: [read[1][0], state])
    check_method(logical, read[1], lambda state: call("X86ISA:XR", quote(key), quote(NIL), state))
    check_method(public_writer, write[0], lambda value, state: [write[1][0], value, state], writer=True)
    check_method(logical_writer, write[1],
                 lambda value, state: call("X86ISA:XW", quote(key), quote(NIL), value, state), writer=True)
    dispatcher, selector, body = fix
    same(schema.signature(dispatcher, 2, [NIL, NIL], [NIL], NIL), ("X86ISA", "X86-ELEM-FIX"),
         "element fix dispatcher")
    field_arg, value = dispatcher[2]
    same(selector, call("EQL", field_arg, quote(key)), "fix selector")
    same(body, call("ACL2:BOOL-FIX$INLINE", value), "fix body")
    return public, logical


def check_samples(samples):
    enable_key, handle_key = ([sym("KEYWORD", spelling)] for spelling, _ in READERS)
    enable, handle = [enable_key], [handle_key]
    both = [[enable, handle]]
    enable_only, handle_only = [[enable]], [[handle]]
    same(samples, [
        [sym("KEYWORD", "EMPTY"), NIL, TRUTH, TRUTH],
        [sym("KEYWORD", "ENABLE-FALSE"), enable_only, NIL, TRUTH],
        [sym("KEYWORD", "HANDLE-FALSE"), handle_only, TRUTH, NIL],
        [sym("KEYWORD", "BOTH-FALSE"), both, NIL, NIL],
        [sym("KEYWORD", "BAD-VALUE"), [[["pair", enable_key, 7], handle]], TRUTH, TRUTH],
        [sym("KEYWORD", "BAD-ORDER"), [[handle, enable]], TRUTH, TRUTH],
        [sym("KEYWORD", "BAD-TAIL"), ["pair", both[0], sym("KEYWORD", "BAD")], NIL, NIL],
        [sym("KEYWORD", "ATOM"), 0, TRUTH, TRUTH],
        [sym("KEYWORD", "ENABLE-FIXED"), handle_only, TRUTH, NIL],
        [sym("KEYWORD", "HANDLE-FIXED"), enable_only, NIL, TRUTH],
    ], "native reader and fix observations")


def check(document):
    schema_data = schema.FIXTURE.read_bytes()
    schema.read_pinned(schema_data)
    snapshot = json.loads(schema_data)
    for key in ("acl2_commit", "acl2_tree", "x86isa_exec", "book", "book_sha256"):
        same(document[key], snapshot[key], f"certified {key}")
    same(document["schema_sha256"], schema.PIN, "logical schema digest")
    same(document["app_view_sha256"], app_view.PIN, "shared writer and fix digest")
    reader.pinned_rows()
    defaults = functions(json.loads(order.FIXTURE.read_bytes()))
    by_key = {symbol(field[1])[1]: field for field in snapshot["fields"]}
    lowered = []
    for (spelling, lean), row in zip(READERS, document["readers"], strict=True):
        public, logical = check_field(row, by_key[spelling], spelling, defaults)
        lowered.extend(((lean, public), (lean + "A", logical)))
    check_samples(document["samples"])
    dispatcher, _, fix_body = document["readers"][0][4]
    return lowered, (dispatcher[2][1], fix_body), document["samples"]


def render_source(lowered, fix, samples):
    definitions = []
    for lean, (sig, body, _) in lowered:
        parameters = formals(sig[2])
        definitions.append(f"""def {lean}Name : Name := {name(symbol(sig[0]))}
def {lean}Formals : List Name := {names(parameters)}
def {lean} : Raw :=
  {term(body)}
""")
    value, fix_body = fix
    definitions.append(f"""def fixFormals : List Name := {names([symbol(value)])}
def fixCase : Raw :=
  {term(fix_body)}
""")
    rows = ",\n".join("  (" + ", ".join(map(object_term, row[1:])) + ")" for row in samples)
    return """-- Generated from corpus/acl2/x86-logical-schema/boolean-readers-8.7.json.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Source

open Standard Translated

""" + "\n".join(definitions) + f"""
def observations : List (Object × Object × Object) := [
{rows}]

end Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "Boolean readers fixture digest")
    return check(json.loads(data))


def export(checkout, output):
    (fields, samples), book_hash = read_world(checkout, output.with_suffix(".export.log"),
                                             "c3-export-boolean-readers", "boolean-readers.lisp")
    snapshot = json.loads(schema.FIXTURE.read_bytes())
    document = {key: snapshot[key] for key in ("acl2_commit", "acl2_tree", "x86isa_exec", "book")}
    document.update(book_sha256=book_hash, schema_sha256=schema.PIN, app_view_sha256=app_view.PIN,
                    readers=fields, samples=samples)
    check(document)
    rows = []
    for key, value in document.items():
        if key in ("readers", "samples"):
            entries = ",\n".join("    " + json.dumps(row, separators=(",", ":")) for row in value)
            rows.append(f'  "{key}": [\n{entries}\n  ]')
        else:
            rows.append(f'  "{key}": {json.dumps(value)}')
    output.write_text("{\n" + ",\n".join(rows) + "\n}\n", encoding="utf-8")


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
            export(args.checkout, args.emit)
        else:
            generated = render_source(*read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated Boolean reader source")
                print("Persistent Boolean readers match the pinned source, fix branches and observations")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
