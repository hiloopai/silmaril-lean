#!/usr/bin/env python3
"""Pin the logical PML4 body, the marking-view binder, and the total reader."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_app_view_reader as reader
import check_closure_dependencies as closure
import check_object_order as order
from check_cache_lookup import check_signature, emit_body, emit_observations, lambda_application, raw_digest
from check_status_accessors import NIL, ROOT, TRUTH, call, functions, quote, same, sym
from check_x86_run import symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-pml4-walk/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/Pml4Walk/Source.lean"
PIN = "367c0b9a3aed83a5b2a54c659c680675ba6c60ac9772420d9f17f7206e7dab5e"
PARENT = ("X86ISA", "IA32E-LA-TO-PA-PML4-TABLE")
LINEAR, BASE, ADDR, ENTRY, STATE = (sym("X86ISA", name) for name in
                                   ("LIN-ADDR", "BASE-ADDR", "P-ENTRY-ADDR", "ENTRY", "X86"))
RESUME = sym("ACL2", "PML4-AFTER-MARKING")
LAMBDA = sym("COMMON-LISP", "LAMBDA")
KEY = sym("KEYWORD", "MARKING-VIEW")
MARK = ("X86ISA", "MARKING-VIEW?")


def marking_actual(body):
    _, branch = lambda_application(body)
    same(branch[:2], [sym("COMMON-LISP", "IF"), call("NOT", call("X86ISA:APP-VIEW", STATE))],
         "PML4 view condition")
    scope = branch[2]
    for _ in range(7):
        _, scope = lambda_application(scope)
    actuals, _ = lambda_application(scope)
    for formal, actual in actuals.items():
        if formal != MARK:
            same(actual, ["symbol", *formal], "PML4 marking-view forwarding")
    return actuals[MARK]



def prelude_projection(body, marking):
    _, branch = lambda_application(body)
    op, test, system, early = branch
    actuals = []
    for name in (LINEAR, BASE, ADDR, ENTRY):
        bindings, system = lambda_application(system)
        identity = symbol(name)
        for formal, actual in bindings.items():
            if formal != identity:
                same(actual, ["symbol", *formal], "PML4 prefix forwarding")
        actuals.append(bindings[identity])
    linear, base, address, entry = actuals
    same(linear, call("ACL2:LOGEXT", quote(48), call("ACL2:LOGHEAD$INLINE", quote(48), LINEAR)),
         "PML4 linear address fix")
    same(base, call("BITOPS:PART-INSTALL-WIDTH-LOW$INLINE", quote(0),
                    call("ACL2:LOGHEAD$INLINE", quote(52), BASE), quote(12), quote(0)),
         "PML4 base fix")
    same(address, call("X86ISA:PML4-TABLE-ENTRY-ADDR$INLINE", LINEAR, BASE), "PML4 address call")
    same(entry, call("X86ISA:RM-LOW-64", ADDR, STATE), "PML4 physical read call")
    # The pure access-field locals are composed at the separately checked permission call.
    continuation = [RESUME, LINEAR, ADDR, ENTRY, marking]
    read_scope = [[LAMBDA, [ENTRY, LINEAR, ADDR, STATE], continuation], entry, LINEAR, ADDR, STATE]
    address_scope = [[LAMBDA, [ADDR, LINEAR, STATE], read_scope], address, LINEAR, STATE]
    normalized = [[LAMBDA, [LINEAR, BASE, STATE], address_scope], linear, base, STATE]
    return [op, test, normalized, early]


def check_record_rule():
    data = order.FIXTURE.read_bytes()
    same(order.checked_source(data), order.SOURCE.read_text(encoding="utf-8"), "checked record rules")
    table = functions(json.loads(data))
    (key,), defaults = table["X86ISA", "X86-ELEM-DEFAULT"]
    (type_key, value), predicates = table["X86ISA", "X86-ELEM-P"]
    same(order.field_cases(defaults, key, NIL)["MARKING-VIEW"], quote(TRUTH), "MARKING-VIEW default")
    same(order.field_cases(predicates, type_key, TRUTH)["MARKING-VIEW"],
         call("ACL2:BOOLEANP", value), "MARKING-VIEW record type")


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, parent = document["parent"]
    same(raw_digest(sig, parent), check_signature(sig, PARENT, nodes), "PML4 parent body digest")
    actual = document["actual"]
    same(actual, marking_actual(parent), "original PML4 marking-view binder")
    same(actual, call("X86ISA:MARKING-VIEW", STATE), "PML4 marking-view state input")
    (wsig, wrapper), (asig, abstract) = document["reader"]
    for name, signature, body in [("MARKING-VIEW", wsig, wrapper), ("MARKING-VIEW$A", asig, abstract)]:
        same(raw_digest(signature, body), check_signature(signature, ("X86ISA", name), nodes),
             f"{name} body digest")
    same(wrapper, call("X86ISA:MARKING-VIEW$A", wsig[2][0]), "logical marking-view wrapper")
    same(abstract, call("X86ISA:XR", quote(KEY), quote(NIL), asig[2][0]), "logical marking-view reader")
    check_record_rule()
    _, formals, xr = next(row for row in reader.pinned_rows() if symbol(row[0]) == ("X86ISA", "XR"))
    same(raw_digest([None, None, formals], xr), nodes["X86ISA", "XR"]["body_sha256"], "checked XR digest")
    bodies = "\n\n".join([
        emit_body("prelude", [LINEAR, BASE, STATE], prelude_projection(parent, actual)),
        emit_body("markingView", wsig[2], wrapper),
        emit_body("markingViewA", asig[2], abstract),
        emit_body("readMarking", [STATE], actual),
        emit_observations("observations", document["observations"], 2),
    ])
    return f"""-- Generated from the certified ACL2 8.7 logical PML4 walk and marking-view binder.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "PML4 walk fixture digest")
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
            (parent, bodies, actual, observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-pml4-walk", "pml4-walk.lisp")
            document = dict(book_sha256=book, parent=parent, reader=bodies, actual=actual,
                            observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            rendered = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(rendered, encoding="utf-8")
            else:
                same(rendered, SOURCE.read_text(encoding="utf-8"), "generated logical PML4 source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
