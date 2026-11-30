#!/usr/bin/env python3
"""Pin the logical APP-VIEW and its generated DEFABSSTOBJ interface."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_logical_schema import FIXTURE as SCHEMA, PIN as SCHEMA_PIN, props, signature
from check_status_accessors import (FIXTURE as STATUS, NIL, ROOT, TRUTH, call, checked_source,
                                    field_default, functions, object_term, quote, same, sym)
from check_x86_run import symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-logical-schema/app-view-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Schema/AppView/Source.lean"
PIN = "76f162514c33940a16ca5ae2247245b5ceb0732940dbb84e227816f9d9e2f1ca"
KEY = sym("KEYWORD", "APP-VIEW")
SECTIONS = ("interface", "corr_clause", "definitions", "fix_case", "obligations", "theorems",
            "read_samples", "fix_samples")


def x86(name):
    return sym("X86ISA", name)


def check_writer_path(expect):
    expect(x86("XW"), lambda field, index, value, state:
           call("X86ISA:X86REC-SET", call("CONS", field, index), value, state))

    def set_record(key, value, state):
        record, entries, bad, updated = [sym("RSTOBJ2", name) for name in
                                         ("REC", "REC1", "BAD", "NEW-REC1")]

        def bind(parameters, body, *args):
            return [call("LAMBDA", parameters, body), *args]

        rebuilt = bind([updated, bad], call("IF", updated, call("CONS", updated, bad), bad),
                       call("X86ISA:X86REC-SET1", key, call("X86ISA:X86-ELEM-FIX-TOP", key, value),
                            entries), bad)
        with_bad = bind([bad, entries, value, key], rebuilt, call("CDR", record), entries, value, key)
        with_entries = bind([entries, key, value, record], with_bad,
                            call("CAR", record), key, value, record)
        return bind([record, value, key], with_entries, call("X86ISA:X86REC-TO-MTR", state), value, key)

    def set_entry(key, value, entries):
        end = call("ENDP", entries)
        head, tail = call("CAR", entries), call("CDR", entries)
        head_key = call("CAR", head)
        omit = call("EQUAL", value, call("X86ISA:X86-ELEM-DEFAULT-TOP", key))
        entry = call("CONS", key, value)
        return call("IF", call("IF", end, end, call("ACL2:<<", key, head_key)),
                    call("IF", omit, entries, call("CONS", entry, entries)),
                    call("IF", call("EQUAL", key, head_key),
                         call("IF", omit, tail, call("CONS", entry, tail)),
                         call("CONS", head, call("X86ISA:X86REC-SET1", key, value, tail))))

    expect(x86("X86REC-SET"), set_record)
    expect(x86("X86REC-SET1"), set_entry, lambda _key, _val, entries: call("X86ISA:X86REC-P1", entries))
    expect(x86("X86-ELEM-FIX-TOP"), lambda key, value:
           call("X86ISA:X86-ELEM-FIX", call("CAR", key), value))
    expect(sym("ACL2", "BOOL-FIX$INLINE"), lambda value: call("IF", value, quote(TRUTH), quote(NIL)))


def check_obligations(document, interface):
    st, foundation, corr, reader, writer, recog, create = interface
    value = sym("ACL2", "V")
    boolean = call("ACL2:BOOLEANP", value)

    def implies(hypothesis, conclusion):
        return call("ACL2:IMPLIES", hypothesis, conclusion)

    def and_guard(hypothesis):
        return call("IF", hypothesis, boolean, quote(NIL))

    def obligation(method, kind, term):
        return [x86(f"{method[2]}{{{kind}}}"), term]

    same(document["obligations"], [
        obligation(create[0], "CORRESPONDENCE", [corr, [create[2]], [create[1]]]),
        obligation(create[0], "PRESERVED", [recog[1], [create[1]]]),
        obligation(reader[0], "CORRESPONDENCE",
                   implies([corr, foundation, st], call("EQUAL", [reader[2], foundation], [reader[1], st]))),
        obligation(writer[0], "CORRESPONDENCE", implies(and_guard([corr, foundation, st]),
                   [corr, [writer[2], value, foundation], [writer[1], value, st]])),
        obligation(writer[0], "PRESERVED", implies(and_guard([recog[1], st]), [recog[1], [writer[1], value, st]])),
        NIL, NIL,
    ], "DEFABSSTOBJ obligations")


def check_theorems(theorems):
    abstract = x86("X86$A")
    st = x86("X86")
    i, j, value = (sym("ACL2", name) for name in ("I", "J", "V"))
    fld = sym("RSTOBJ2", "FLD")

    def xr(field, index, state):
        return call("X86ISA:XR", field, index, state)

    same(theorems, [
        [x86("ELEM-P-OF-XR-APP-VIEW"), call("ACL2:BOOLEANP", xr(quote(KEY), i, abstract))],
        [x86("XR-OF-NIL"), call("EQUAL", xr(fld, i, quote(NIL)), call("X86ISA:X86-ELEM-DEFAULT", fld))],
        [x86("X86P-XW"), call("ACL2:IMPLIES", call("X86ISA:X86P", st),
                             call("X86ISA:X86P", call("X86ISA:XW", x86("FLD"), x86("INDEX"), x86("VAL"), st)))],
        [x86("XR-OF-XW-INTRA-FIELD"),
         call("EQUAL", xr(fld, i, call("X86ISA:XW", fld, j, value, abstract)),
              call("IF", call("EQUAL", i, j), call("X86ISA:X86-ELEM-FIX", fld, value), xr(fld, i, abstract)))],
    ], "logical theorem projections")


def check(document):
    schema_data = SCHEMA.read_bytes()
    same(document["schema_sha256"], sha256(schema_data).hexdigest(), "foundation schema identity")
    same(document["schema_sha256"], SCHEMA_PIN, "foundation schema pin")
    schema = json.loads(schema_data)
    for key in ("acl2_commit", "acl2_tree", "x86isa_exec", "book", "book_sha256"):
        same(document[key], schema[key], f"{key} in the certified world")
    schema_meta = schema["interface"]
    field = next(row for row in schema["fields"] if row[1] == KEY)
    reader, writer, recog, create = field[4], field[5], *schema_meta[7]
    expected_interface = [schema_meta[i] for i in (1, 4, 5)] + [
        [row[0] for row in method] for method in (reader, writer, recog, create)]
    same(document["interface"], expected_interface, "APP-VIEW interface tuple")
    _, foundation, corr, *_ = expected_interface
    same(document["corr_clause"], [corr, [foundation, x86("X86$A")],
         call("EQUAL", [reader[1][0], *reader[1][2]], [reader[2][0], *reader[2][2]])], "APP-VIEW CORR clause")

    indexed = {}
    for row, body, guard in document["definitions"]:
        name = signature(row)
        same(name in indexed, False, "duplicate logical declaration")
        indexed[name] = row, body, guard
    populated = set()

    def expect(name, body, guard=lambda *_: quote(TRUTH), expected_signature=None):
        identity = symbol(name)
        row, actual_body, actual_guard = indexed[identity]
        args = [] if row[2] == NIL else row[2]
        if expected_signature is not None:
            same(row, expected_signature, f"signature for {identity}")
        else:
            signature(row, len(args), [NIL] * len(args), [NIL], NIL)
        same(actual_body, body(*args), f"logical body for {identity}")
        same(actual_guard, guard(*args), f"guard for {identity}")
        populated.add(identity)

    expect(reader[0][0], lambda state: [reader[1][0], state], expected_signature=reader[0])
    expect(reader[1][0], lambda state: call("X86ISA:XR", quote(KEY), quote(NIL), state),
           expected_signature=reader[1])
    expect(writer[0][0], lambda value, state: [writer[1][0], value, state],
           lambda value, _state: call("ACL2:BOOLEANP", value), writer[0])
    expect(writer[1][0], lambda value, state: call("X86ISA:XW", quote(KEY), quote(NIL), value, state),
           lambda value, _state: call("ACL2:BOOLEANP", value), writer[1])
    expect(recog[0][0], lambda state: [recog[1][0], state], expected_signature=recog[0])
    expect(create[1][0], lambda: schema_meta[8], expected_signature=create[1])
    check_writer_path(expect)
    same(set(indexed), populated, "logical declaration set")

    fix_row, selector, fixed = document["fix_case"]
    same(signature(fix_row, 2, [NIL, NIL], [NIL], NIL), ("X86ISA", "X86-ELEM-FIX"), "fix dispatcher")
    key, value = fix_row[2]
    same(selector, call("EQL", key, quote(KEY)), "APP-VIEW fix case selector")
    same(fixed, call("ACL2:BOOL-FIX$INLINE", value), "APP-VIEW fix case body")
    same(props(field[0][1:])["FIX"], call("ACL2:BOOL-FIX", value), "APP-VIEW schema fix")
    check_obligations(document, expected_interface)
    check_theorems(document["theorems"])

    status_data = STATUS.read_bytes()
    checked_source(status_data)
    default = field_default(functions(json.loads(status_data)), KEY)
    same(default, TRUTH, "APP-VIEW persistent default")
    same(default, props(field[0][1:])["INITIALLY"], "APP-VIEW foundation initializer")
    reads = document["read_samples"]
    same([(symbol(label)[1], valid, result) for label, _, valid, result in reads], [
        ("EMPTY", TRUTH, TRUTH), ("STORED-FALSE", TRUTH, NIL), ("OTHER-FIELD", TRUTH, TRUTH),
        ("LATER-KEY", TRUTH, NIL), ("BAD-VALUE", NIL, TRUTH), ("ATOM", NIL, TRUTH),
        ("BAD-TAIL", NIL, NIL),
    ], "native reader observations")
    fixes = document["fix_samples"]
    same(fixes, [[NIL, NIL, NIL, reads[1][1]], [TRUTH, TRUTH, TRUTH, NIL], [0, TRUTH, TRUTH, NIL]],
         "native fix observations")
    return default, reads, fixes


def render_source(default, reads, fixes):
    def observation(label, state, valid, result):
        return (f'  ("{symbol(label)[1]}", {object_term(state)}, '
                f'{str(valid == TRUTH).lower()}, {object_term(result)})')

    read_rows = ",\n".join(observation(*row) for row in reads)
    fix_rows = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in fixes)
    return f"""-- Generated from the pinned APP-VIEW interface export.
module

public import Silmaril.Logic.ACL2.X86Run.Status.RecordDefs
public import Silmaril.Logic.ACL2.X86Schema.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Schema.AppView.Source

open Standard
open X86Run.Status

def accessor : Accessor :=
  ⟨{object_term(KEY)}, {object_term(default)}, X86Schema.Source.appViewPosition⟩

def boolFix (value : Object) : Object :=
  if value = Object.nil then Object.nil else Object.truth

def create : Object := Object.nil

def readSamples : List (String × Object × Bool × Object) := [
{read_rows}]

def fixSamples : List (Object × Object × Object × Object) := [
{fix_rows}]

end Silmaril.Logic.ACL2.X86Schema.AppView.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "APP-VIEW fixture digest")
    return check(json.loads(data))


def export(checkout, path):
    native, book_hash = read_world(checkout, path.with_suffix(".export.log"),
                                   "c3-export-app-view", "logical-schema.lisp")
    schema = json.loads(SCHEMA.read_bytes())
    document = {key: schema[key] for key in ("acl2_commit", "acl2_tree", "x86isa_exec", "book")}
    document.update({"book_sha256": book_hash, "schema_sha256": SCHEMA_PIN})
    document.update(zip(SECTIONS, native, strict=True))
    check(document)
    lines = []
    for key, value in document.items():
        if key in SECTIONS:
            rows = ",\n".join("    " + json.dumps(row, separators=(",", ":")) for row in value)
            lines.append(f'  "{key}": [\n{rows}\n  ]')
        else:
            lines.append(f'  "{key}": {json.dumps(value)}')
    path.write_text("{\n" + ",\n".join(lines) + "\n}\n", encoding="utf-8")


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
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated Lean APP-VIEW source")
                print("APP-VIEW bodies, obligations and observations match the pinned logical interface")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
