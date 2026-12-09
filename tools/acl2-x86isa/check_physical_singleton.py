#!/usr/bin/env python3
"""Check the pinned physical-memory fold with empty and singleton inputs."""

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

FIXTURE = ROOT / "corpus/acl2/x86-physical-singleton/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/PhysicalByteRead/Source.lean"
PIN = "b5d6c85c6cedcbc707be04c19d0bb9d9c6e463f50b13fd7f27128846d869d5be"
IDENTITY = ("X86ISA", "READ-FROM-PHYSICAL-MEMORY")


def generate(document):
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    node = nodes[IDENTITY]
    sig, raw = document["definition"]
    same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                   node["stobj_function"]), IDENTITY, "physical read signature")
    encoded = json.dumps([sig[2], raw], separators=(",", ":")).encode()
    same(sha256(encoded).hexdigest(), node["body_sha256"], "physical read translated body")
    rows = document["observations"]
    same(bool(rows) and all(len(row) == 3 for row in rows), True, "native physical read rows")
    cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
    return f"""-- Generated from the pinned physical-memory fold fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Source

open Standard Translated

def foldFormals : List Name := {names(formals(sig[2]))}
def fold : Raw :=
  {term(raw)}

def observations : List (Object × Object × Object) := [
{cases}]

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "physical read fixture digest")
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
            (definition, observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-physical-singleton", "physical-singleton.lisp")
            document = dict(book_sha256=book, closure_sha256=closure.PIN,
                            definition=definition, observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated physical read source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
