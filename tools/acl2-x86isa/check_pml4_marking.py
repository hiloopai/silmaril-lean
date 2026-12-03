#!/usr/bin/env python3
"""Pin the PML4 marking value and both calls to the checked physical writer."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_peripheral_write as physical
from check_cache_lookup import check_signature, emit_body, emit_observations, raw_digest
from check_status_accessors import ROOT, call, same, sym
from check_x86_run import symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-pml4-marking/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/Pml4Marking/Source.lean"
PIN = "bd76d6d9aab125ecec0503361fb98b913a0505ac47d6ef95423d90e54ff78aa8"
PARENT = ("X86ISA", "IA32E-LA-TO-PA-PML4-TABLE")
WRITER = ("X86ISA", "WM-LOW-64")
QUOTE = sym("COMMON-LISP", "QUOTE")
ADDR, ENTRY, STATE = (sym("X86ISA", name) for name in ("P-ENTRY-ADDR", "ENTRY", "X86"))
DEFINITIONS = [
    ("present", "PAGE-PRESENT"), ("accessed", "ACCESSED-BIT"),
    ("presentField", "IA32E-PAGE-TABLESBITS->P$INLINE"),
    ("accessedField", "IA32E-PAGE-TABLESBITS->A$INLINE"),
    ("setAccessed", "SET-ACCESSED-BIT"), ("setField", "!IA32E-PAGE-TABLESBITS->A$INLINE"),
]


def marking_calls(term):
    if not isinstance(term, list) or not term or term[0] == QUOTE:
        return []
    if term[0] == sym(*WRITER):
        return [term]
    return [actual for subterm in term for actual in marking_calls(subterm)]


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, digest = document["parent"]
    same(digest, check_signature(sig, PARENT, nodes), "PML4 parent body digest")
    sig, digest = document["writer"]
    same(digest, check_signature(sig, WRITER, nodes), "physical writer digest")
    existing_sig, existing_body = physical.read_pinned(physical.FIXTURE.read_bytes())["definitions"][0]
    same([sig, digest], [existing_sig, raw_digest(existing_sig, existing_body)], "existing physical writer proof pin")
    declarations = []
    for (label, name), (sig, body) in zip(DEFINITIONS, document["definitions"], strict=True):
        same(raw_digest(sig, body), check_signature(sig, ("X86ISA", name), nodes), f"{name} body digest")
        declarations.append(emit_body(label, sig[2], body))
    actual = call("X86ISA:WM-LOW-64", ADDR, call("X86ISA:SET-ACCESSED-BIT", ENTRY), STATE)
    same(document["calls"], [actual, actual], "two PML4 marking calls")
    declarations.extend([
        emit_body("write", [ADDR, ENTRY, STATE], actual),
        emit_observations("fieldObservations", document["fieldCases"], 8),
        emit_observations("writeObservations", document["writeCases"], 4),
    ])
    bodies = "\n\n".join(declarations)
    return f"""-- Generated from the certified ACL2 8.7 logical PML4 marking calls.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "PML4 marking fixture digest")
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
            ((sig, raw), (wsig, writer), bodies, calls, fields, writes), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-pml4-marking", "pml4-marking.lisp")
            same(calls, marking_calls(raw), "native PML4 marking call projection")
            document = dict(book_sha256=book, parent=[sig, raw_digest(sig, raw)],
                            writer=[wsig, raw_digest(wsig, writer)], definitions=bodies,
                            calls=calls, fieldCases=fields, writeCases=writes)
            lines = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                     for key, value in document.items()]
            generate(document)
            args.emit.write_text("{\n" + ",\n".join(lines) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated logical PML4 marking source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
