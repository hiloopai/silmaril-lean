#!/usr/bin/env python3
"""Reproduce and lower the pinned logical TLB lookup and cached result."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_cached_address_result import check_projection, FORMALS as RESULT_FORMALS
from check_logical_schema import signature
from check_status_accessors import ROOT, call, object_term, same, sym
from check_step import names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-cache-lookup/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/CacheLookup/Source.lean"
PIN = "d9318215e3aa8baa543e44a19de1ab27030fa3c8a408a3628a80370f37053ea7"
PARENT = ("X86ISA", "IA32E-LA-TO-PA")
DEFINITIONS = {
    "honsEqual": ("ACL2", "HONS-EQUAL"),
    "honsAssocEqual": ("ACL2", "HONS-ASSOC-EQUAL"),
    "honsGet": ("ACL2", "HONS-GET"),
    "tlb": ("X86ISA", "TLB"),
    "tlbA": ("X86ISA", "TLB$A"),
}
LAMBDA = sym("COMMON-LISP", "LAMBDA")
QUOTE = sym("COMMON-LISP", "QUOTE")
ADDRESS, ENTRY, STATE, MISS = RESULT_FORMALS
KEY, CACHE = (sym("X86ISA", name) for name in ("TLB-KEY", "TLB"))
LOOKUP_FORMALS = [ADDRESS, KEY, STATE, MISS]


def lambda_application(raw):
    head, *actuals = raw
    operator, parameters, body = head
    same(operator, LAMBDA, "translated lambda")
    bindings = {symbol(formal): value for formal, value in zip(parameters, actuals, strict=True)}
    same(len(bindings), len(parameters), "distinct translated lambda formals")
    return bindings, body


def cache_reader_scopes(raw, cache_read):
    if not isinstance(raw, list) or not raw or raw[0] == QUOTE:
        return
    head = raw[0]
    if isinstance(head, list) and head and head[0] == LAMBDA:
        bindings, body = lambda_application(raw)
        if bindings.get(symbol(CACHE)) == cache_read:
            for formal in (ADDRESS, STATE):
                same(bindings.get(symbol(formal)), formal, "cache reader state/address forwarding")
            yield body
    for child in raw:
        yield from cache_reader_scopes(child, cache_read)


def project_parent(body):
    cache_read = call("X86ISA:TLB", STATE)
    lookup = call("CDR", call("ACL2:HONS-GET", KEY, CACHE))
    (cache_scope,) = cache_reader_scopes(body, cache_read)
    key_bindings, entry_scope = lambda_application(cache_scope)
    same(key_bindings[symbol(KEY)][0], sym("X86ISA", "TLB-KEY-FAST"), "translation key constructor")
    for formal in (ADDRESS, STATE, CACHE):
        same(key_bindings.get(symbol(formal)), formal, "cache key scope forwarding")
    entry_bindings, branch = lambda_application(entry_scope)
    same(entry_bindings[symbol(ENTRY)], lookup, "translated lookup actual")
    for formal in (ADDRESS, STATE, CACHE, KEY):
        same(entry_bindings.get(symbol(formal)), formal, "cache entry scope forwarding")
    projected = [*branch[:3], MISS]
    check_projection(RESULT_FORMALS, projected)
    return [cache_read, lookup, projected]


def raw_digest(sig, body):
    return sha256(json.dumps([sig[2], body], separators=(",", ":")).encode()).hexdigest()


def check_signature(sig, ident, nodes):
    node = nodes[ident]
    same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                   node["stobj_function"]), ident, f"{ident[1]} signature")
    return node["body_sha256"]


def emit_body(label, scope, body):
    return (f"def {label}Formals : List Name := {names(formals(scope))}\n"
            f"def {label} : Raw :=\n  {term(body)}")


def emit_observations(label, rows, size):
    same(bool(rows) and all(len(row) == size for row in rows), True, f"{label} observation rows")
    cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
    return f"def {label} : List ({' × '.join(['Object'] * size)}) := [\n{cases}]"


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, digest = document["parent"]
    same(digest, check_signature(sig, PARENT, nodes), "translation body digest")
    same(len(document["definitions"]), len(DEFINITIONS), "lookup definition count")
    declarations = []
    for (label, ident), (sig, body) in zip(DEFINITIONS.items(), document["definitions"], strict=True):
        same(raw_digest(sig, body), check_signature(sig, ident, nodes), f"{label} translated body digest")
        declarations.append(emit_body(label, sig[2], body))

    read, lookup, result = document["projection"]
    same(read, call("X86ISA:TLB", STATE), "translation cache reader")
    same(lookup, call("CDR", call("ACL2:HONS-GET", KEY, CACHE)), "translation cache lookup")
    check_projection(RESULT_FORMALS, result)
    declarations.append(emit_body("lookup", [KEY, CACHE], lookup))
    with_state = call("CDR", call("ACL2:HONS-GET", KEY, read))
    selector = [[LAMBDA, RESULT_FORMALS, result], ADDRESS, with_state, STATE, MISS]
    declarations.append(emit_body("select", LOOKUP_FORMALS, selector))
    declarations.append(emit_observations("lookupObservations", document["lookup_observations"], 3))
    declarations.append(emit_observations("stateObservations", document["state_observations"], 7))
    bodies = "\n\n".join(declarations)
    return f"""-- Generated from the pinned cache lookup fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "cache lookup fixture digest")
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
            ((sig, body), definitions, lookup_rows, state_rows), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-cache-lookup", "cache-lookup.lisp")
            document = dict(book_sha256=book, parent=[sig, raw_digest(sig, body)], definitions=definitions,
                            projection=project_parent(body), lookup_observations=lookup_rows,
                            state_observations=state_rows)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated cache lookup source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
