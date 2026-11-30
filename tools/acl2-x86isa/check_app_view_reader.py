#!/usr/bin/env python3
"""Check and lower the logical APP-VIEW reader slice from the pinned exports."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_app_view as app_view
import check_object_order as order
import check_status_accessors as status
from check_dependencies import direct_calls, require
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

SOURCE = status.ROOT / "Silmaril/Logic/ACL2/X86Run/Status/AppView/Source.lean"

# The two large dispatch bodies reuse the checked field-rule projection.
DECLARATIONS = (
    ("X86ISA", "APP-VIEW", "appView"),
    ("X86ISA", "APP-VIEW$A", "appViewA"),
    ("X86ISA", "XR", "xr"),
    ("X86ISA", "X86REC-GET", "get"),
    ("X86ISA", "X86REC-GET1", "get1"),
    ("X86ISA", "X86REC-TO-MTR", "toMtr"),
    ("X86ISA", "X86REC-P", "recP"),
    ("X86ISA", "X86REC-P1", "recP1"),
    ("X86ISA", "X86-ELEM-DEFAULT-TOP", "elemDefaultTop"),
    ("X86ISA", "X86-ELEM-P-TOP", "elemPTop"),
    ("ACL2", "BOOL-FIX$INLINE", "boolFix"),
    ("X86ISA", "TTY-BUFFERP", "ttyBufferP"),
    ("COMMON-LISP", "ENDP", "endp"),
    ("ACL2", "<<", "before"),
    ("X86ISA", "X86-ELEM-DEFAULT", None),
    ("X86ISA", "X86-ELEM-P", None),
)

ADAPTERS = {
    ("COMMON-LISP", "CAR"): 1,
    ("COMMON-LISP", "CDR"): 1,
    ("COMMON-LISP", "CONSP"): 1,
    ("COMMON-LISP", "NULL"): 1,
    ("COMMON-LISP", "NOT"): 1,
    ("COMMON-LISP", "ATOM"): 1,
    ("ACL2", "LEXORDER"): 2,
    ("ACL2", "UNSIGNED-BYTE-P"): 2,
}


def pinned_rows():
    app_data = app_view.FIXTURE.read_bytes()
    app_view.read_pinned(app_data)
    order_data = order.FIXTURE.read_bytes()
    require(order.checked_source(order_data) == order.SOURCE.read_text(), "record-rule source drift")
    status_data = status.FIXTURE.read_bytes()
    status.checked_source(status_data)
    records = status.functions(json.loads(status_data))
    ordered = status.functions(json.loads(order_data))
    for ident in records.keys() & ordered.keys():
        require(records[ident] == ordered[ident], f"record source disagreement for {ident}")
    # The generic Lean dispatch proof uses the shared ordered rule list for both bodies.
    default_args, default_body = ordered["X86ISA", "X86-ELEM-DEFAULT"]
    type_args, type_body = ordered["X86ISA", "X86-ELEM-P"]
    defaults = order.field_cases(default_body, default_args[0], status.NIL)
    predicates = order.field_cases(type_body, type_args[0], status.TRUTH)
    require(list(defaults) == list(predicates), "default and predicate cases use different order")
    definitions = records | ordered
    for row, body, _ in json.loads(app_data)["definitions"]:
        definitions[symbol(row[0])] = (row[2], body)
    return [[status.sym(package, spelling), *definitions[package, spelling]]
            for package, spelling, _ in DECLARATIONS]


def check_rows(rows, pinned):
    require(len(rows) == len(pinned), "reader declaration count differs from pin")
    for row, expected in zip(rows, pinned):
        require(row == expected, f"reader body or formals differ for {symbol(expected[0])}")


def generate(rows):
    declarations = {symbol(row[0]): len(formals(row[1])) for row in rows}
    adapters = declarations | ADAPTERS
    adapters[("COMMON-LISP", "CONS")] = 2
    adapters[("COMMON-LISP", "EQUAL")] = 2
    adapters[("COMMON-LISP", "IF")] = 3
    rendered = []
    for (_, _, lean_name), (ident, parameters, body) in zip(DECLARATIONS, rows, strict=True):
        if lean_name is None:
            continue
        parameters = formals(parameters)
        for callee, arity in direct_calls(body, parameters).items():
            require(adapters.get(callee) == arity, f"unexpected helper call {callee}/{arity}")
        rendered.append(f"""def {lean_name}Name : Name := {name(symbol(ident))}
def {lean_name}Formals : List Name := {names(parameters)}
def {lean_name} : Raw :=
  {term(body)}
""")
    return """-- Generated from the pinned APP-VIEW, x86-status and x86-order exports.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.AppView.Source

open Translated

""" + "\n".join(rendered) + "\nend Silmaril.Logic.ACL2.X86Run.Status.AppView.Source\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path)
    parser.add_argument("--emit-native", type=Path)
    parser.add_argument("--emit-lean", type=Path)
    args = parser.parse_args()
    if bool(args.checkout) != bool(args.emit_native):
        parser.error("--checkout and --emit-native are required together")
    try:
        rows = pinned_rows()
        if args.checkout:
            native, book = read_world(args.checkout, args.emit_native.with_suffix(".log"),
                                      "c3-export-app-view-reader", "app-view-reader.lisp")
            require(book == json.loads(app_view.FIXTURE.read_bytes())["book_sha256"], "wrong machine book digest")
            check_rows(native, rows)
            args.emit_native.write_text(json.dumps(native, separators=(",", ":")) + "\n")
        generated = generate(rows)
        if args.emit_lean:
            args.emit_lean.write_text(generated)
        else:
            require(SOURCE.read_text() == generated, "generated APP-VIEW reader slice differs from source")
        print(f"Checked {len(rows)} pinned APP-VIEW reader and helper declarations")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
