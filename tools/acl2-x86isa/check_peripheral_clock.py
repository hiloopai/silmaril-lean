#!/usr/bin/env python3
"""Check the clock projection and selected logical definitions from ACL2 8.7."""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_logical_schema as schema
import check_object_order as order
import check_peripheral_counter as counter
import check_peripheral_write as physical
from check_status_accessors import NIL, ROOT, TRUTH, call, field_default, functions, object_term, quote, same, sym
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-peripheral-clock/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/PeripheralClock/Source.lean"
PIN = "ff4e7aa4fe6418a5d0f6ed3c140969c2232f03db05c71437597ce96ab9c824ec"
DECLARATIONS = (
    ("LAST-CLOCK-EVENT", 1, "readCount"),
    ("LAST-CLOCK-EVENT$A", 1, "readCountA"),
    ("!LAST-CLOCK-EVENT", 2, "writeCount"),
    ("!LAST-CLOCK-EVENT$A", 2, "writeCountA"),
    ("RFLAGS", 1, "readFlags"),
    ("RFLAGS$A", 1, "readFlagsA"),
    ("MEMI", 2, "readByte"),
    ("MEMI$A", 2, "readByteA"),
    ("!FAULT", 2, "writeFault"),
    ("!FAULT$A", 2, "writeFaultA"),
    ("RFLAGSBITS->INTF$INLINE", 1, "interruptFlag"),
    ("RFLAGSBITS-FIX$INLINE", 1, "fixFlags"),
)
OBSERVATIONS = (
    ("phase_observations", "phaseObservations", 3),
    ("flag_observations", "flagObservations", 2),
    ("write_observations", "writeObservations", 4),
)


def project_clock(sig, body):
    """Return the isolated clock binding and the prefix ending at that binding."""
    physical.prefix(sig, body)
    state, = sig[2]
    phase = deepcopy(body)
    tick = phase[0][2][3]
    store = tick[0][2]
    write = store[0][2]
    clock = write[0][2]
    op, binders, tty = clock[0]
    elapsed = sym("X86ISA", "LAST-CLOCK-EVENT")
    same([op, binders, *clock[1:]], [counter.LAMBDA, [elapsed, state], [elapsed, state], state],
         "clock state and elapsed bindings")
    same(tty[0][:2], [counter.LAMBDA, [state]], "TTY continuation state binder")
    tty[0][2] = state
    return [clock, phase]


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    timestamp = counter.read_pinned(counter.FIXTURE.read_bytes())
    physical.check(physical.read_pinned(physical.FIXTURE.read_bytes()))
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["physical_sha256"], physical.PIN, "pinned physical-write phase")
    same(document["schema_sha256"], schema.PIN, "pinned logical schema")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "clock declaration count")
    for (spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = "X86ISA", spelling
        node = nodes[identity]
        same(schema.signature(sig, arity, node["stobjs_in"], node["stobjs_out"], node["stobj_function"]),
             identity, "clock declaration identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"translated body for {spelling}")

    fields = {symbol(row[1])[1]: row for row in json.loads(schema.FIXTURE.read_bytes())["fields"]}
    definitions = functions(json.loads(order.FIXTURE.read_bytes()))
    (field_formal, value), pred = definitions["X86ISA", "X86-ELEM-P"]
    predicates = order.field_cases(pred, field_formal, TRUTH)
    checks = (
        ("LAST-CLOCK-EVENT", 0, call("ACL2:NATP", value), ((4, 0), (5, 2))),
        ("RFLAGS", 2, call("ACL2:UNSIGNED-BYTE-P", quote(32), value), ((4, 4),)),
        ("MEM", 0, call("ACL2:UNSIGNED-BYTE-P", quote(8), value), ((4, 6),)),
        ("FAULT", NIL, quote(TRUTH), ((5, 8),)),
    )
    for key, default, predicate, signatures in checks:
        field = fields[key]
        attrs = schema.props(field[0][1:])
        same(attrs["INITIALLY"], default, f"{key} schema default")
        same(field_default(definitions, field[1]), default, f"{key} record default")
        same(predicates[key], predicate, f"{key} record predicate")
        for schema_index, row_index in signatures:
            same([sig for sig, _ in rows[row_index:row_index + 2]], field[schema_index][:2],
                 f"{key} public and logical signatures")

    fixes = []
    for key, (sig, test, fix) in zip(("LAST-CLOCK-EVENT", "FAULT"), document["fix_cases"], strict=True):
        same(schema.signature(sig, 2, [NIL, NIL], [NIL], NIL),
             ("X86ISA", "X86-ELEM-FIX"), "clock fix dispatcher")
        field, value = sig[2]
        same(test, call("EQL", field, quote(fields[key][1])), f"{key} fix key")
        expected = call("ACL2:NFIX", value) if key == "LAST-CLOCK-EVENT" else value
        same(fix, expected, f"{key} selected fix")
        fixes.append(([value], fix))

    sig, body = timestamp["definitions"][0]
    projections = project_clock(sig, body)
    same(document["projections"], projections, "clock and prefix projections")
    for key, _, arity in OBSERVATIONS:
        same(all(len(row) == arity for row in document[key]), True, f"complete {key}")
    return sig, projections, fixes


def generate(document):
    sig, (transition, phase), fixes = check(document)
    definitions = []
    for (_, _, lean), (row_sig, body) in zip(DECLARATIONS, document["definitions"], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(row_sig[0]))}
def {lean}Formals : List Name := {names(formals(row_sig[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    for lean, (fix_args, fix) in zip(("countFix", "faultFix"), fixes, strict=True):
        definitions.append(f"""def {lean}Formals : List Name := {names(formals(fix_args))}
def {lean} : Raw :=
  {term(fix)}
""")
    definitions.append(f"""def stateFormals : List Name := {names(formals(sig[2]))}
def transition : Raw :=
  {term(transition)}

def phase : Raw :=
  {term(phase)}
""")
    for key, lean, arity in OBSERVATIONS:
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in document[key])
        types = " × ".join(["Object"] * arity)
        definitions.append(f"def {lean} : List ({types}) := [\n{samples}]\n")
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical peripheral clock fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "clock fixture digest")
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
                "c3-export-peripheral-clock", "peripheral-clock.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN,
                            physical_sha256=physical.PIN, schema_sha256=schema.PIN)
            document.update(zip(("definitions", "fix_cases", "projections",
                                 *(key for key, _, _ in OBSERVATIONS)), native, strict=True))
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated clock source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
