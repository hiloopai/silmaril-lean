#!/usr/bin/env python3
"""Check the certified timestamp phase of the logical peripheral definition."""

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
from check_status_accessors import NIL, ROOT, TRUTH, call, field_default, functions, object_term, quote, same, sym
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-peripheral-counter/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/Timestamp/Source.lean"
PIN = "cce8bcde32abd42bc57e6f0f63f3cfa52d62637a1f577b144f0de8b91187dbb2"
KEY = sym("KEYWORD", "TIME-STAMP-COUNTER")
IF = sym("COMMON-LISP", "IF")
LAMBDA = sym("COMMON-LISP", "LAMBDA")
DECLARATIONS = (
    ("X86ISA", "X86-EXEC-PERIPHERALS", 1, "peripherals"),
    ("X86ISA", "TIME-STAMP-COUNTER", 1, "read"),
    ("X86ISA", "TIME-STAMP-COUNTER$A", 1, "readA"),
    ("X86ISA", "!TIME-STAMP-COUNTER", 2, "write"),
    ("X86ISA", "!TIME-STAMP-COUNTER$A", 2, "writeA"),
    ("X86ISA", "N64$INLINE", 1, "narrow"),
    ("ACL2", "NFIX", 1, "nfix"),
)


def counter_phase(sig, body):
    """Keep the two sequential bindings and return the newly stored state."""
    state, = sig[2]
    outer, function, actual = body
    same([function, actual], [quote(sig[0]), state], "peripheral outer bindings")
    binder, (function_var, state_var), choose = outer
    same(binder, LAMBDA, "peripheral outer lambda")
    same(state_var, state, "peripheral input binding")
    same(function_var, sym("ACL2", "__FUNCTION__"), "peripheral function binding")
    selector, view, original, update = choose
    same([selector, view, original], [IF, call("X86ISA:APP-VIEW", state), state],
         "peripheral early return")

    next_binder, next_value, old_state = update
    same(old_state, state, "timestamp input state")
    op, (value_var, old_var), inner = next_binder
    same([op, old_var], [LAMBDA, state], "timestamp value binding")
    store_binder, store, carry = inner
    op, (new_var, carry_var), _continuation = store_binder
    same([op, new_var, carry_var, carry], [LAMBDA, state, value_var, value_var],
         "timestamp continuation binding")
    same(store, call("X86ISA:!TIME-STAMP-COUNTER", value_var, old_var), "timestamp store")
    same(next_value, call("X86ISA:N64$INLINE", call("ACL2:BINARY-+", quote(1),
                                                  call("X86ISA:TIME-STAMP-COUNTER", state))),
         "timestamp next value")
    return [[LAMBDA, next_binder[1], [[LAMBDA, store_binder[1], new_var], store, carry]],
            next_value, old_state]


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "counter declaration count")
    for (package, spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = package, spelling
        node = nodes[identity]
        same(schema.signature(sig, arity, node["stobjs_in"], node["stobjs_out"], node["stobj_function"]),
             identity, "counter declaration identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"translated body for {spelling}")

    schema_data = schema.FIXTURE.read_bytes()
    schema.read_pinned(schema_data)
    same(document["schema_sha256"], schema.PIN, "pinned logical schema")
    field = next(row for row in json.loads(schema_data)["fields"] if row[1] == KEY)
    props = schema.props(field[0][1:])
    same((props["TYPE"], props["INITIALLY"]),
         ([sym("COMMON-LISP", "SATISFIES"), sym("ACL2", "NATP")], 0), "timestamp field schema")
    same([sig for sig, _ in rows[1:5]], field[4][:2] + field[5][:2], "timestamp public and logical signatures")
    reader.pinned_rows()
    definitions = functions(json.loads(order.FIXTURE.read_bytes()))
    same(field_default(definitions, KEY), 0, "timestamp record default")
    (field_formal, value), body = definitions["X86ISA", "X86-ELEM-P"]
    cases = order.field_cases(body, field_formal, TRUTH)
    same(cases["TIME-STAMP-COUNTER"], call("ACL2:NATP", value), "timestamp record predicate")
    fix_sig, test, fix = document["fix_case"]
    same(schema.signature(fix_sig, 2, [NIL, NIL], [NIL], NIL),
         ("X86ISA", "X86-ELEM-FIX"), "timestamp fix dispatcher")
    key, value = fix_sig[2]
    same(test, call("EQL", key, quote(KEY)), "timestamp fix key")
    same(fix, call("ACL2:NFIX", value), "timestamp selected fix")
    same(fix, props["FIX"], "generated fix agrees with field declaration")
    return counter_phase(*rows[0]), value, fix


def generate(document):
    phase, fix_value, fix = check(document)
    rows = document["definitions"]
    definitions = []
    for (_, _, _, lean), (sig, body) in zip(DECLARATIONS[1:], rows[1:], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(sig[0]))}
def {lean}Formals : List Name := {names(formals(sig[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    definitions.append(f"""def advanceFormals : List Name := {names(formals(rows[0][0][2]))}
def advance : Raw :=
  {term(phase)}

def fixFormals : List Name := {names(formals([fix_value]))}
def fixCase : Raw := {term(fix)}
""")
    for key, lean, arity in (("phase_observations", "phaseObservations", 3),
                             ("write_observations", "writeObservations", 3),
                             ("width_observations", "widthObservations", 2)):
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in document[key])
        types = " × ".join(["Object"] * arity)
        definitions.append(f"def {lean} : List ({types}) := [\n{samples}]\n")
    body = "\n".join(definitions)
    return f"""-- Generated from the pinned logical peripheral counter fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Source

open Standard Translated

{body}
end Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "timestamp fixture digest")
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
                "c3-export-peripheral-counter", "peripheral-counter.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN, schema_sha256=schema.PIN)
            document.update(zip(("definitions", "fix_case", "phase_observations",
                                 "write_observations", "width_observations"), native, strict=True))
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated counter source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
