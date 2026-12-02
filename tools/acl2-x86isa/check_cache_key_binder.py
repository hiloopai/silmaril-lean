#!/usr/bin/env python3
"""Reproduce and lower the original translated IA32E-LA-TO-PA key actual."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_tlb_key as constructor
from check_cache_lookup import (ADDRESS, KEY, MISS, PARENT, STATE, cache_reader_scopes,
                                check_signature, emit_body, lambda_application, project_parent,
                                raw_digest)
from check_status_accessors import ROOT, call, object_term, quote, same, sym
from check_step import names
from check_x86_run import NIL, formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-cache-key-binder/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/CacheKeyBinder/Source.lean"
PIN = "d3983e619ca3b4380e18428641d34d9f8927b3cba47b34456f68b36214c9527b"


def key_actual(body):
    # Check the reader and entry scopes consumed by the preceding lookup proof.
    read, _, _ = project_parent(body)
    (scope,) = cache_reader_scopes(body, read)
    bindings, _ = lambda_application(scope)
    return bindings[symbol(KEY)]


def expected_call(scope):
    wp, smep, smap, ac, nxe, supervisor, access, cpl, vpn = scope
    branch = quote(NIL)
    for mode, code in reversed(list(zip("RWX", range(3), strict=True))):
        branch = call("IF", call("EQL", access, quote(sym("KEYWORD", mode))), quote(code), branch)
    return call("X86ISA:TLB-KEY-FAST", wp, smep, smap, ac, nxe, supervisor, branch, cpl, vpn)


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, digest = document["parent"]
    same(digest, check_signature(sig, PARENT, nodes), "translation body digest")
    key_scope, actual = document["key_binder"]
    constructor_sig = constructor.read_pinned(constructor.FIXTURE.read_bytes())["definitions"][0][0]
    same(key_scope, constructor_sig[2], "key binder input order")
    same(actual, expected_call(key_scope), "translated TLB key actual")

    rows = document["observations"]
    same(bool(rows) and all(len(row) == 7 and len(row[1]) == len(key_scope) for row in rows),
         True, "native key binder observation rows")
    cases = ",\n".join("  (" + ", ".join([object_term(address),
        "![" + ", ".join(map(object_term, args)) + "]", *map(object_term, tail)]) + ")"
        for address, args, *tail in rows)
    select_formals = names(formals([ADDRESS, *key_scope, STATE, MISS]))
    return f"""-- Generated from the pinned IA32E-LA-TO-PA key binder.
module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Source
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Source

open Standard Translated

{emit_body("accessCode", [key_scope[6]], actual[7])}

{emit_body("key", key_scope, actual)}

def selectFormals : List Name := {select_formals}
def select : Raw :=
  .lambda CacheLookup.Source.selectFormals CacheLookup.Source.select
    (RawArgs.ofList [.var ⟨"X86ISA", "LIN-ADDR"⟩, key, .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩])

def observations : List (Object × (Fin 9 → Object) × Object × Object × Object × Object × Object) := [
{cases}]

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "key binder fixture digest")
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
            ((sig, body), binder, rows), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-cache-key-binder", "cache-key-binder.lisp")
            same(binder[1], key_actual(body), "native key binder projection")
            document = dict(book_sha256=book, parent=[sig, raw_digest(sig, body)],
                            key_binder=binder, observations=rows)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated key binder source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
