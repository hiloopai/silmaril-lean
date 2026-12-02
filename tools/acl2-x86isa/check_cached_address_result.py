#!/usr/bin/env python3
"""Check the pinned cached-address result with an explicit cache-miss value."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_logical_schema import signature
from check_status_accessors import ROOT, call, object_term, quote, same, sym
from check_step import names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-cached-address-result/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/CachedAddressResult/Source.lean"
PIN = "e4089bb4f588938c159470e682617c459466629918065d652fcaebed137512f8"
IDENTITY = ("X86ISA", "IA32E-LA-TO-PA")
IF = sym("COMMON-LISP", "IF")
QUOTE = sym("COMMON-LISP", "QUOTE")
ADDRESS, ENTRY, STATE = (sym("X86ISA", name) for name in ("LIN-ADDR", "TLB-ENTRY", "X86"))
MISS = sym("ACL2", "C3-CACHE-MISS-RESULT")
FORMALS = [ADDRESS, ENTRY, STATE, MISS]


def cache_entry_branches(raw):
    if not isinstance(raw, list) or not raw or raw[0] == QUOTE:
        return
    if raw[:2] == [IF, ENTRY]:
        yield raw
    else:
        for child in raw:
            yield from cache_entry_branches(child)


def check_projection(scope, projected):
    same(scope, FORMALS, "cache result formals")
    nil = quote(sym("COMMON-LISP", "NIL"))
    cached_address = call("ACL2:LOGAPP", quote(12), ADDRESS, ENTRY)
    hit = call("CONS", nil, call("CONS", cached_address, call("CONS", STATE, nil)))
    same(projected, [IF, ENTRY, hit, MISS], "cache result branch")


def project_parent(raw):
    branch, = cache_entry_branches(raw)
    projected = [*branch[:3], MISS]
    check_projection(FORMALS, projected)
    return [FORMALS, projected]


def generate(document):
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    node = nodes[IDENTITY]
    sig, digest = document["parent"]
    same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                   node["stobj_function"]), IDENTITY, "translation signature")
    same(digest, node["body_sha256"], "translation body digest")
    scope, projected = document["projection"]
    check_projection(scope, projected)
    rows = document["observations"]
    same(bool(rows) and all(len(row) == 5 for row in rows), True, "native cache result rows")
    cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
    return f"""-- Generated from the pinned cached-address result fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Source

open Standard Translated

def resultFormals : List Name := {names(formals(scope))}
def result : Raw :=
  {term(projected)}

def observations : List (Object × Object × Object × Object × Object) := [
{cases}]

end Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "cached-address result fixture digest")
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
            ((sig, raw), projection, observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-cached-address-result", "cached-address-result.lisp")
            same(projection, project_parent(raw), "native cache result projection")
            digest = sha256(json.dumps([sig[2], raw], separators=(",", ":")).encode()).hexdigest()
            document = dict(book_sha256=book, closure_sha256=closure.PIN,
                            parent=[sig, digest], projection=projection, observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated cache result source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
