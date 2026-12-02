#!/usr/bin/env python3
"""Reproduce and lower the pinned logical TLB key constructors."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_logical_schema import signature
from check_status_accessors import ROOT, object_term, same
from check_step import names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-tlb-key/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/TlbKey/Source.lean"
PIN = "9f55ffdc72991dbb3cf2fe60956e52ad01275f732ecd0a02cfc94ef4f4da1317"
DEFINITIONS = {
    "fast": ("X86ISA", "TLB-KEY-FAST"),
    "key": ("X86ISA", "TLB-KEY"),
    "bitFix": ("ACL2", "BFIX$INLINE"),
    "twoBitFix": ("X86ISA", "2BITS-FIX"),
    "vpnFix": ("X86ISA", "36BITS-FIX"),
}


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    same(len(document["definitions"]), len(DEFINITIONS), "constructor definition count")
    declarations = []
    for (label, ident), (sig, body) in zip(DEFINITIONS.items(), document["definitions"]):
        node = nodes[ident]
        same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                       node["stobj_function"]), ident, f"{label} signature")
        digest = sha256(json.dumps([sig[2], body], separators=(",", ":")).encode()).hexdigest()
        same(digest, node["body_sha256"], f"{label} translated body digest")
        declarations.append(f"def {label}Formals : List Name := {names(formals(sig[2]))}\n"
                            f"def {label} : Raw :=\n  {term(body)}")
    rows = document["observations"]
    same(bool(rows) and all(len(row) == 11 for row in rows), True, "native observation rows")
    cases = ",\n".join(f"  (⟨{', '.join(map(object_term, args))}⟩, {object_term(key)}, {object_term(fast)})"
                        for *args, key, fast in rows)
    bodies = "\n\n".join(declarations)
    return f"""-- Generated from the pinned TLB key constructor fixture.
module

public import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Defs
public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Source

open Standard Translated

{bodies}

def observations : List (Fields × Object × Object) := [
{cases}]

end Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "TLB key fixture digest")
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
            (definitions, observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-tlb-key", "tlb-key.lisp")
            document = dict(book_sha256=book, definitions=definitions, observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated TLB key source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
