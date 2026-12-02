#!/usr/bin/env python3
"""Check the pinned compatibility-mode address continuation and its Lean fixture."""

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

FIXTURE = ROOT / "corpus/acl2/x86-segment-interval/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/SegmentInterval/Source.lean"
PIN = "8bd7d66c45c8433b5e20a999b93575896ac13e420ce2e88c729eb8700db15ec7"
DECLARATIONS = (("X86ISA", "EA-TO-LA$INLINE"), ("X86ISA", "N32$INLINE"))
IF = sym("COMMON-LISP", "IF")
LAMBDA = sym("COMMON-LISP", "LAMBDA")


def compatibility_continuation(sig, body):
    """Identify the exact continuation of SEGMENT-BASE-AND-BOUNDS in mode 1."""
    mode, address, segment, size, state = sig[2]
    op, wide, _, next_mode = body
    same((op, wide), (IF, call("EQL", mode, quote(0))), "64-bit discriminator")
    op, compatible, branch, _ = next_mode
    same((op, compatible), (IF, call("EQL", mode, quote(1))), "compatibility discriminator")
    op, _selector_test, _bad_selector, continuation = branch
    same(op, IF, "null-selector gate")
    binder, bounds, *actuals = continuation
    same(bounds, call("X86ISA:SEGMENT-BASE-AND-BOUNDS$INLINE", mode, segment, state),
         "compatibility bounds call")
    same(actuals, [address, segment, size], "compatibility continuation arguments")
    op, scope, pure = binder
    same((op, scope), (LAMBDA, [sym("ACL2", "MV"), *actuals]),
         "compatibility continuation binders")
    return scope, pure


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    nodes = {symbol(node["id"]): node for node in graph["declarations"]}
    ea, narrow = document["definitions"]
    for identity, (sig, body) in zip(DECLARATIONS, (ea, narrow), strict=True):
        node = nodes[identity]
        same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                       node["stobj_function"]), identity, "declaration signature")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{identity[1]} translated body")
    scope, pure = compatibility_continuation(*ea)
    observations = document["observations"]
    same(bool(observations) and all(len(row) == 5 for row in observations),
         True, "native result row shape")
    cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in observations)
    return f"""-- Generated from the pinned compatibility-mode address fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Source

open Standard Translated

def continuationFormals : List Name := {names(formals(scope))}
def continuation : Raw :=
  {term(pure)}

def narrowFormals : List Name := {names(formals(narrow[0][2]))}
def narrow : Raw :=
  {term(narrow[1])}

def observations : List (Object × Object × Object × Object × Object) := [
{cases}]

end Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "segment-interval fixture digest")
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
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-segment-interval", "segment-interval.lisp")
            document = dict(book_sha256=book, closure_sha256=closure.PIN,
                            definitions=definitions, observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated segment interval source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
