#!/usr/bin/env python3
"""Pin the logical PML4 entry fields and projected continuation calls."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_cache_lookup import check_signature, emit_body, emit_observations, lambda_application, raw_digest
from check_status_accessors import ROOT, call, quote, same, sym
from check_x86_run import symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-pml4-entry-fields/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/Pml4EntryFields/Source.lean"
PIN = "0bd1274057241126b0d583546e88ab02b7b2a45f02f6547d35499b117c89464d"
PARENT = ("X86ISA", "IA32E-LA-TO-PA-PML4-TABLE")
DEFINITIONS = [
    ("pageUser", "PAGE-USER-SUPERVISOR"), ("pageWrite", "PAGE-READ-WRITE"),
    ("pageExecuteDisable", "PAGE-EXECUTE-DISABLE"),
    ("entryUser", "IA32E-PAGE-TABLESBITS->U/S$INLINE"),
    ("entryWrite", "IA32E-PAGE-TABLESBITS->R/W$INLINE"),
    ("entryExecuteDisable", "IA32E-PAGE-TABLESBITS->XD$INLINE"),
    ("entryPdpt", "IA32E-PML4EBITS->PDPT$INLINE"),
    ("fixTable", "IA32E-PAGE-TABLESBITS-FIX"), ("fixPml4", "IA32E-PML4EBITS-FIX"),
]


def x86(name):
    return sym("X86ISA", name)


LINEAR, ENTRY, STATE = map(x86, ("LIN-ADDR", "ENTRY", "X86"))
ACCESS = list(map(x86, ("U/S-ALL", "R/W-ALL", "X/D-ALL")))
CONTROL = list(map(x86, ("WP", "SMEP", "SMAP", "AC", "NXE", "IMPLICIT-SUPERVISOR-ACCESS", "R-W-X", "CPL")))
BASE = x86("PAGE-DIR-PTR-TABLE-BASE-ADDR")
FLAG = x86("FAULT-FLG")
RESULT = sym("ACL2", "MV")
FAULT = sym("ACL2", "OUTSIDE-PROJECTION")


def bind(term, name):
    env, body = lambda_application(term)
    for formal, actual in env.items():
        if formal != symbol(name):
            same(actual, ["symbol", *formal], f"{name[2]} scoped forwarding")
    return env[symbol(name)], body


def project(body):
    _, wrapper = lambda_application(body)
    op, test, system, _ = wrapper
    same([op, test], [sym("COMMON-LISP", "IF"), call("NOT", call("X86ISA:APP-VIEW", STATE))],
         "PML4 system-view branch")
    for formal in ("LIN-ADDR", "BASE-ADDR", "P-ENTRY-ADDR", "ENTRY"):
        _, system = bind(system, x86(formal))
    fields = []
    for formal in ACCESS:
        actual, system = bind(system, formal)
        fields.append(actual)
    _, system = bind(system, x86("MARKING-VIEW?"))
    permission, system = bind(system, RESULT)
    unpack, branch = lambda_application(system)
    op, flag, _, success = branch
    same([op, flag], [sym("COMMON-LISP", "IF"), FLAG], "PML4 permission split")
    base, success = bind(success, BASE)
    stage, _ = bind(success, RESULT)
    return [*fields, permission, unpack[symbol(FLAG)], unpack[symbol(STATE)], base, stage]


def projections():
    fields = [call(f"X86ISA:{identity}", ENTRY) for _, identity in DEFINITIONS[:3]]
    permission = call("X86ISA:PAGING-ENTRY-NO-PAGE-FAULT-P", quote(3), LINEAR,
                      ENTRY, *ACCESS, *CONTROL, STATE)
    base = call("ASH", call("X86ISA:IA32E-PML4EBITS->PDPT$INLINE", ENTRY), quote(12))
    stage = call("X86ISA:IA32E-LA-TO-PA-PAGE-DIR-PTR-TABLE", LINEAR, BASE, *ACCESS, *CONTROL, STATE)
    return [*fields, permission, call("ACL2:MV-NTH", quote(0), RESULT),
            call("ACL2:MV-NTH", quote(2), RESULT), base, stage]


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    parent_sig, parent_digest = document["parent"]
    same(parent_digest, check_signature(parent_sig, PARENT, nodes), "PML4 parent body digest")
    declarations = []
    for (label, name), (sig, body) in zip(DEFINITIONS, document["definitions"], strict=True):
        same(raw_digest(sig, body), check_signature(sig, ("X86ISA", name), nodes), f"{name} body digest")
        declarations.append(emit_body(label, sig[2], body))
    actuals = document["actuals"]
    same(actuals, projections(), "PML4 projected inputs and state threading")
    user, write, xd, permission, flag, state, base, stage = actuals
    field_actuals = dict(zip(map(symbol, ACCESS), (user, write, xd), strict=True))
    permission = [permission[0], *(field_actuals.get(symbol(arg), arg)
                  if isinstance(arg, list) and arg and arg[0] == "symbol" else arg
                  for arg in permission[1:])]
    # Scope the exact successful-arm actual under the original flag and state projections.
    stage = [stage[0], LINEAR, base, user, write, xd, *stage[6:-1], state]
    declarations.extend([
        emit_body("permission", [LINEAR, ENTRY, STATE, *CONTROL], permission),
        emit_body("nextCall", [LINEAR, ENTRY, RESULT, FAULT, *CONTROL], call("IF", flag, FAULT, stage)),
        emit_observations("observations", document["observations"], 8),
    ])
    bodies = "\n\n".join(declarations)
    return f"""-- Generated from the certified ACL2 8.7 logical PML4 fields and binders.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "PML4 field fixture digest")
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
            ((sig, raw), bodies, actuals, observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-pml4-entry-fields", "pml4-entry-fields.lisp")
            same(actuals, project(raw), "native PML4 post-read projection")
            document = dict(book_sha256=book, parent=[sig, raw_digest(sig, raw)],
                            definitions=bodies, actuals=actuals, observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated logical PML4 field source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
