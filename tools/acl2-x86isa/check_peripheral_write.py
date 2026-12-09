#!/usr/bin/env python3
"""Check the logical physical-write path and its exact peripheral prefix."""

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
import check_peripheral_counter as counter
from check_status_accessors import NIL, ROOT, TRUTH, call, field_default, functions, object_term, quote, same, sym
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-peripheral-write/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/PeripheralWrite/Source.lean"
PIN = "080e00dd8df231184e849a3e671688d37e6be6ff180a009789daca1903104f3f"
MEM = sym("KEYWORD", "MEM")
DECLARATIONS = (
    ("X86ISA", "WM-LOW-64", 3, "write64"),
    ("X86ISA", "WM-LOW-32$INLINE", 3, "write32"),
    ("X86ISA", "!MEMI", 3, "byte"),
    ("X86ISA", "!MEMI$A", 3, "byteA"),
    ("BITOPS", "PART-SELECT-WIDTH-LOW$INLINE", 3, "select"),
    ("ACL2", "IFIX", 1, "ifix"),
)
OBSERVATIONS = (
    ("write_observations", "writeObservations", 5),
    ("byte_observations", "byteObservations", 4),
    ("phase_observations", "phaseObservations", 4),
)


def prefix(sig, body):
    """Project the prefix by returning the state bound by the physical phase."""
    # Validate the original bindings through the timestamp store.
    counter.counter_phase(sig, body)
    outer, function, incoming = body
    guard, view, early, tick = outer[2]
    tick_op, value, state = tick
    store_op, store, carry = tick_op[2]
    phase_op, phase_actual = store_op[2]
    op, binders, _continuation = phase_op
    same([op, binders], [counter.LAMBDA, [state]], "physical phase continuation binding")
    same(phase_actual, call("IF", call("X86ISA:APP-VIEW", state), state,
                            call("X86ISA:WM-LOW-64", quote(256), carry, state)), "physical phase call")
    phase = [[op, binders, state], phase_actual]
    stored = [[store_op[0], store_op[1], phase], store, carry]
    advanced = [[tick_op[0], tick_op[1], stored], value, state]
    return [[outer[0], outer[1], [guard, view, early, advanced]], function, incoming]


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    timestamp = counter.read_pinned(counter.FIXTURE.read_bytes())
    counter.check(timestamp)
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["counter_sha256"], counter.PIN, "pinned timestamp phase")
    same(document["schema_sha256"], schema.PIN, "pinned logical schema")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "physical writer declaration count")
    for (package, spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = package, spelling
        node = nodes[identity]
        same(schema.signature(sig, arity, node["stobjs_in"], node["stobjs_out"], node["stobj_function"]),
             identity, "physical writer identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"translated body for {spelling}")

    schema_data = schema.FIXTURE.read_bytes()
    schema.read_pinned(schema_data)
    field = next(row for row in json.loads(schema_data)["fields"] if row[1] == MEM)
    attrs = schema.props(field[0][1:])
    same(attrs["TYPE"][:2], [sym("COMMON-LISP", "ARRAY"), [sym("COMMON-LISP", "UNSIGNED-BYTE"), 8]],
         "byte array field type")
    same(attrs["INITIALLY"], 0, "memory field initial value")
    same([sig for sig, _ in rows[2:4]], field[5][:2], "memory writer signatures")

    reader.pinned_rows()
    definitions = functions(json.loads(order.FIXTURE.read_bytes()))
    same(field_default(definitions, MEM), 0, "persistent memory default")
    (field_formal, value), body = definitions["X86ISA", "X86-ELEM-P"]
    same(order.field_cases(body, field_formal, TRUTH)["MEM"],
         call("ACL2:UNSIGNED-BYTE-P", quote(8), value), "memory entry predicate")

    fix_sig, test, fix = document["fix_case"]
    same(schema.signature(fix_sig, 2, [NIL, NIL], [NIL], NIL),
         ("X86ISA", "X86-ELEM-FIX"), "memory fix dispatcher")
    key, value = fix_sig[2]
    same(test, call("EQL", key, quote(MEM)), "memory fix key")
    same(fix, call("ACL2:LOGHEAD$INLINE", quote(8), call("ACL2:IFIX", value)), "memory byte fix")

    outer_sig, body = timestamp["definitions"][0]
    for obs, _, arity in OBSERVATIONS:
        same(all(len(row) == arity for row in document[obs]), True, f"complete {obs}")
    return outer_sig, body, prefix(outer_sig, body), [value], fix


def generate(document):
    sig, body, phase, fix_args, fix = check(document)
    definitions = []
    for (_, _, _, lean), (row_sig, translated) in zip(DECLARATIONS, document["definitions"], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(row_sig[0]))}
def {lean}Formals : List Name := {names(formals(row_sig[2]))}
def {lean} : Raw :=
  {term(translated)}
""")
    definitions.append(f"""def fixFormals : List Name := {names(formals(fix_args))}
def fixCase : Raw :=
  {term(fix)}

def peripheralsFormals : List Name := {names(formals(sig[2]))}
def peripherals : Raw :=
  {term(body)}

def physicalPhase : Raw :=
  {term(phase)}
""")
    for key, lean, arity in OBSERVATIONS:
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in document[key])
        types = " × ".join(["Object"] * arity)
        definitions.append(f"def {lean} : List ({types}) := [\n{samples}]\n")
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical peripheral physical-write fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "physical write fixture digest")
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
            native, book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-peripheral-physical-write", "peripheral-physical-write.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN,
                            counter_sha256=counter.PIN, schema_sha256=schema.PIN)
            document.update(zip(("definitions", "fix_case", *(key for key, _, _ in OBSERVATIONS)),
                                 native, strict=True))
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated physical write source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
