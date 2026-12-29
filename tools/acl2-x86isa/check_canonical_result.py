#!/usr/bin/env python3
"""Check the final lambda of the pinned 64-bit effective-to-linear address branch."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_segment_interval as interval
from check_logical_schema import signature
from check_status_accessors import NIL, ROOT, call, object_term, quote, same, sym
from check_step import names, term
from check_x86_run import formals
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-canonical-result/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/CanonicalResult/Source.lean"
PIN = "43bf33e7afa65e4e93038fccf1e6c221b02c66e3b469572288ddb95d8ead9386"
CANONICAL = ("X86ISA", "CANONICAL-ADDRESS-P$INLINE")


def finalizer(sig, body):
    """Retain the final lambda, with the candidate linear address as its input."""
    mode, *_ = sig[2]
    op, wide, application, _ = body
    same((op, wide), (interval.IF, call("EQL", mode, quote(0))), "64-bit discriminator")
    binder, _candidate = application
    op, scope, result = binder
    same((op, scope), (interval.LAMBDA, [sym("X86ISA", "LIN-ADDR")]), "64-bit finalizer binder")
    return scope, result


def generate(document):
    parent = interval.read_pinned(interval.FIXTURE.read_bytes())
    interval.generate(parent)
    same(document["parent_sha256"], interval.PIN, "pinned address source")
    same(document["book_sha256"], parent["book_sha256"], "certified machine book digest")
    sig, canonical = document["canonical"]
    same(signature(sig, 1, [NIL], [NIL], NIL), CANONICAL, "canonical signature")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    node = next(row for row in graph["declarations"] if row["id"] == sym(*CANONICAL))
    encoded = json.dumps([sig[2], canonical], separators=(",", ":")).encode()
    same(sha256(encoded).hexdigest(), node["body_sha256"], "canonical translated body")
    scope, raw = finalizer(*parent["definitions"][0])
    observations = document["observations"]
    same(bool(observations) and all(len(row) == 2 for row in observations), True, "native result rows")
    cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in observations)
    return f"""-- Generated from the pinned 64-bit canonical-result fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult.Source

open Standard Translated

def finishFormals : List Name := {names(formals(scope))}
def finish : Raw :=
  {term(raw)}

def canonicalFormals : List Name := {names(formals(sig[2]))}
def canonical : Raw :=
  {term(canonical)}

def observations : List (Object × Object) := [
{cases}]

end Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "canonical-result fixture digest")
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
            ((parent, canonical), observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-canonical-result", "canonical-result.lisp")
            pinned = interval.read_pinned(interval.FIXTURE.read_bytes())
            same(parent, pinned["definitions"][0], "native complete address translation")
            document = dict(book_sha256=book, parent_sha256=interval.PIN,
                            canonical=canonical, observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated canonical result source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
