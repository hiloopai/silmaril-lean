#!/usr/bin/env python3
"""Check the pinned logical instruction-pointer read and width conversions."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_address_size as address_size
import check_closure_dependencies as closure
from check_logical_schema import signature
import check_rip_reader as rip
from check_status_accessors import ROOT, object_term, same
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-read-ip/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/ReadIp/Source.lean"
PIN = "dbe3f8878ff05b12fb3d93ce8c5bdf8d4262acb1c03dc6e8351add75e3280595"
DECLARATIONS = (
    ("READ-*IP$INLINE", 2, "read"),
    ("N16$INLINE", 1, "n16"),
    ("N32$INLINE", 1, "n32"),
)


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["selector_sha256"], address_size.PIN, "pinned CS reader and D projection")
    same(document["rip_sha256"], rip.PIN, "pinned RIP reader")
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["constants"], [0, 1, 1], "mode constants and CS index")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "READ-*IP declaration count")
    for (spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = "X86ISA", spelling
        node = nodes[identity]
        same(signature(sig, arity, node["stobjs_in"], node["stobjs_out"], node["stobj_function"]),
             identity, "READ-*IP declaration identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"translated body for {spelling}")

    address_size.read_pinned(address_size.FIXTURE.read_bytes())
    rip.read_pinned(rip.FIXTURE.read_bytes())


def generate(document):
    check(document)
    definitions = []
    for (_, _, lean), (sig, body) in zip(DECLARATIONS, document["definitions"], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(sig[0]))}
def {lean}Formals : List Name := {names(formals(sig[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    for key, lean, count in (("observations", "observations", 5),
                             ("width_observations", "widthObservations", 3)):
        rows = document[key]
        same(all(len(row) == count for row in rows), True, f"complete {key}")
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        types = " × ".join(["Object"] * count)
        definitions.append(f"def {lean} : List ({types}) := [\n{samples}]\n")
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical READ-*IP fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "READ-*IP fixture digest")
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
            (definitions, constants, observations, width_observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-read-ip", "read-ip.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN, selector_sha256=address_size.PIN,
                            rip_sha256=rip.PIN, definitions=definitions, constants=constants,
                            observations=observations, width_observations=width_observations)
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated READ-*IP source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
