#!/usr/bin/env python3
"""Pin the logical no-TLB wrapper dispatch and its PML4 continuation."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_cache_lookup import check_signature, emit_body, emit_observations, lambda_application, raw_digest
from check_status_accessors import ROOT, call, quote, same, sym
from check_x86_run import NIL, TRUTH, is_symbol, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-no-tlb-walk-boundary/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/NoTlbWalkBoundary/Source.lean"
PIN = "e6368c39c73ee826b823887726d9e2620ec77521df7154a263fa227faecacb76"
DEFINITIONS = {label: ("X86ISA", name) for label, name in [
    ("public", "IA32E-LA-TO-PA-WITHOUT-TLB"), ("dispatch", "IA32E-LA-TO-PA-WITHOUT-TLB-INTERNAL"),
    ("pdb", "CR3BITS->PDB$INLINE"), ("cr3Fix", "CR3BITS-FIX$INLINE"),
    ("pml4", "IA32E-LA-TO-PA-PML4-TABLE"),
]}
ADDRESS, WP, SMEP, SMAP, AC, NXE, SUPERVISOR, ACCESS, CPL, STATE = (
    sym("X86ISA", name) for name in ("LIN-ADDR", "WP", "SMEP", "SMAP", "AC", "NXE",
                                   "IMPLICIT-SUPERVISOR-ACCESS", "R-W-X", "CPL", "X86"))
FORMALS = [ADDRESS, WP, SMEP, SMAP, AC, NXE, SUPERVISOR, ACCESS, CPL, STATE]
BASE, CR3, FLAG, PHYS = (sym("X86ISA", name)
                         for name in ("PML4-TABLE-BASE-ADDR", "CR3", "FLG", "PHYS-ADDR"))
MV = sym("ACL2", "MV")
IF = sym("COMMON-LISP", "IF")


def triple(flag, address):
    return call("CONS", flag, call("CONS", address, call("CONS", STATE, quote(NIL))))


def step(raw, expected, label):
    bindings, body = lambda_application(raw)
    for formal, value in expected:
        same(bindings.get(symbol(formal)), value, label)
    rebound = {symbol(formal) for formal, _ in expected}
    for formal, value in bindings.items():
        if formal not in rebound:
            same(value, ["symbol", *formal], f"{label} forwarding")
    return body


def system_view_branch(sig, raw):
    body = step(raw, [(sym("ACL2", "__FUNCTION__"), quote(sig[0]))], "function binder")
    operator, test, active, fallback = body
    same([operator, test, fallback], [IF, call("NOT", call("X86ISA:APP-VIEW", STATE)),
                                     triple(quote(TRUTH), quote(0))], "application-view dispatch")
    return active


def check_public(sig, raw):
    same(sig[2], [ADDRESS, ACCESS, STATE], "public signature order")
    active = system_view_branch(sig, raw)
    # The public wrapper computes control locals in a sequence of lexical bindings.
    while not is_symbol(active[0]):
        _, active = lambda_application(active)
    same(active, [sym(*DEFINITIONS["dispatch"]), *FORMALS], "public call to the internal wrapper")


def check_dispatch(sig, raw):
    same(sig[2], FORMALS, "internal signature order")
    active = system_view_branch(sig, raw)
    normalize_address = call("ACL2:LOGEXT", quote(48), call("ACL2:LOGHEAD$INLINE", quote(48), ADDRESS))
    access_list = quote([sym("KEYWORD", name) for name in ("R", "W", "X")])
    normalize_access = [IF, call("ACL2:MEMBER-EQUAL", ACCESS, access_list), ACCESS, quote(sym("KEYWORD", "R"))]
    access_scope = step(active, [(ADDRESS, normalize_address)], "linear address fix")
    cr3_scope = step(access_scope, [(ACCESS, normalize_access)], "access kind fix")
    page_scope = step(cr3_scope, [(CR3, call("X86ISA:CTRI", quote(3), STATE))], "CR3 read")
    walk_scope = step(page_scope, [(BASE, call("ASH", call("X86ISA:CR3BITS->PDB$INLINE", CR3), quote(12)))],
                      "PML4 table base")
    walk = [sym(*DEFINITIONS["pml4"]), ADDRESS, BASE, *FORMALS[1:]]
    result_scope = step(walk_scope, [(MV, walk)], "PML4 walk actuals")
    test = step(result_scope, [(formal, call("ACL2:MV-NTH", quote(i), MV))
                               for i, formal in enumerate((FLAG, PHYS, STATE))], "walk result projections")
    same(test, [IF, FLAG, triple(quote(TRUTH), quote(0)), triple(FLAG, PHYS)], "walk return branches")


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    declarations = []
    for (label, ident), row in zip(DEFINITIONS.items(), document["definitions"], strict=True):
        sig, body = row
        digest = check_signature(sig, ident, nodes)
        if label in {"public", "pml4"}:
            same(body, digest, f"{label} body digest")
            continue
        if label == "dispatch":
            check_dispatch(sig, body)
        same(raw_digest(sig, body), digest, f"{label} translated body digest")
        declarations.append(emit_body(label, sig[2], body))
    declarations.append(emit_observations("observations", document["observations"], 15))
    bodies = "\n\n".join(declarations)
    return f"""-- Generated from the pinned logical no-TLB walk boundary.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "no-TLB walk boundary fixture digest")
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
            (definitions, rows), book = read_world(args.checkout, args.emit.with_suffix(".export.log"),
                                                   "c3-export-no-tlb-walk-boundary", "no-tlb-walk-boundary.lisp")
            check_public(*definitions[0])
            document = dict(book_sha256=book, definitions=[
                [sig, raw_digest(sig, body) if label in {"public", "pml4"} else body]
                for label, (sig, body) in zip(DEFINITIONS, definitions, strict=True)], observations=rows)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated walk boundary source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
