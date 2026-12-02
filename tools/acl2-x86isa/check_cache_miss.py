#!/usr/bin/env python3
"""Reproduce and lower the pinned cache-entry and miss binders."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_cache_lookup import (ADDRESS, CACHE, ENTRY, KEY, MISS, PARENT, STATE,
                                cache_reader_scopes, check_signature, emit_body, emit_observations,
                                lambda_application, raw_digest)
from check_cached_address_result import FORMALS as HIT_FORMALS, check_projection
from check_status_accessors import ROOT, call, quote, same, sym
from check_step import names, term
from check_x86_run import NIL, formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-cache-miss/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/CacheMiss/Source.lean"
PIN = "8c2198f322d1643bb2e6bca1ac78ab725903da930b7958e4f83fdbd0ea4b734c"
BOUNDARIES = [("ACL2", "HONS-ACONS"), ("X86ISA", "IA32E-LA-TO-PA-WITHOUT-TLB"), ("X86ISA", "!TLB")]
ACCESS, FLAG, PHYS, PPN = (sym("X86ISA", name) for name in ("R-W-X", "FLG", "PHYS-ADDR", "PPN"))
MV = sym("ACL2", "MV")
MISS_FORMALS = [ADDRESS, ACCESS, STATE, KEY, CACHE]


def project_entry(raw):
    (scope,) = cache_reader_scopes(raw, call("X86ISA:TLB", STATE))
    key_bindings, entry_scope = lambda_application(scope)
    same(key_bindings[symbol(KEY)][0], sym("X86ISA", "TLB-KEY-FAST"), "key binder")
    for formal in (ADDRESS, ACCESS, STATE, CACHE):
        same(key_bindings.get(symbol(formal)), formal, "key binder forwarding")
    entry_bindings, branch = lambda_application(entry_scope)
    same(entry_bindings[symbol(ENTRY)], call("CDR", call("ACL2:HONS-GET", KEY, CACHE)), "entry binder actual")
    for formal in MISS_FORMALS:
        same(entry_bindings.get(symbol(formal)), formal, "entry binder forwarding")
    return branch


def check_branch(branch):
    check_projection(HIT_FORMALS, [*branch[:3], MISS])
    outer, inner = lambda_application(branch[3])
    walk = call("X86ISA:IA32E-LA-TO-PA-WITHOUT-TLB", ADDRESS, ACCESS, STATE)
    same(outer, {symbol(MV): walk, symbol(KEY): KEY, symbol(CACHE): CACHE}, "walk actuals")
    values, test = lambda_application(inner)
    projections = [call("ACL2:MV-NTH", quote(i), MV) for i in range(3)]
    same(values, {symbol(formal): actual for formal, actual in
                  zip([FLAG, PHYS, STATE, KEY, CACHE], [*projections, KEY, CACHE], strict=True)},
         "walk result projections")
    op, condition, failure, success = test
    same([op, condition], [sym("COMMON-LISP", "IF"), FLAG], "walk flag test")
    triple = call("CONS", FLAG, call("CONS", PHYS, call("CONS", STATE, quote(NIL))))
    same(failure, triple, "failed walk return")
    page, update = lambda_application(success)
    same(page, {symbol(PPN): call("ACL2:LOGTAIL$INLINE", quote(12), PHYS),
                **{symbol(formal): formal for formal in (FLAG, PHYS, STATE, CACHE, KEY)}},
         "page and original cache")
    write, result = lambda_application(update)
    same(write, {symbol(STATE): call("X86ISA:!TLB", call("ACL2:HONS-ACONS", KEY, PPN, CACHE), STATE),
                 symbol(PHYS): PHYS, symbol(FLAG): FLAG}, "post-walk insertion")
    same(result, triple, "successful walk return")


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, digest = document["parent"]
    same(digest, check_signature(sig, PARENT, nodes), "translation body digest")
    for signature, ident in zip(document["signatures"], BOUNDARIES, strict=True):
        digest = check_signature(signature, ident, nodes)
        if ident == BOUNDARIES[0]:
            same(raw_digest(signature, document["hons_acons"]), digest, "HONS-ACONS logical body")
    branch = document["entry_branch"]
    check_branch(branch)
    return f"""-- Generated from the pinned IA32E-LA-TO-PA cache-entry branch.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Source

open Standard Translated

{emit_body("honsAcons", document["signatures"][0][2], document["hons_acons"])}

{emit_body("miss", MISS_FORMALS, branch[3])}

def entryFormals : List Name := {names(formals([*MISS_FORMALS, ENTRY]))}
def entry : Raw :=
  .ite ({term(ENTRY)}) ({term(branch[2])}) miss

{emit_observations("observations", document["observations"], 8)}

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "cache miss fixture digest")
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
            ((sig, body), signatures, acons, branch, rows), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-cache-miss", "cache-miss.lisp")
            same(branch, project_entry(body), "native entry binder projection")
            document = dict(book_sha256=book, parent=[sig, raw_digest(sig, body)], signatures=signatures,
                            hons_acons=acons, entry_branch=branch, observations=rows)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated cache miss source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
