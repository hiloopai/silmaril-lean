#!/usr/bin/env python3
"""Check the certified logical RM-LOW-32 and RM-LOW-64 bodies and observations."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_cache_lookup import check_signature, emit_body, emit_observations, raw_digest
from check_status_accessors import ROOT, same, sym
from check_x86_run import symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-rm-low-64/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/PhysicalRead/Source.lean"
PIN = "069e275c3b3ad0692633c6830a94ea87182d480d0a6ba6ed3fc09794114fa66a"
DEFINITIONS = [("read32", ("X86ISA", "RM-LOW-32$INLINE")), ("read64", ("X86ISA", "RM-LOW-64"))]
FORMALS = [sym("X86ISA", "ADDR"), sym("X86ISA", "X86")]


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    declarations = []
    for (label, identity), (sig, body) in zip(DEFINITIONS, document["definitions"], strict=True):
        same(raw_digest(sig, body), check_signature(sig, identity, nodes),
             f"{identity[1]} translated body digest")
        same(sig[2], FORMALS, f"{identity[1]} formals")
        declarations.append(emit_body(label, FORMALS, body))
    declarations.append(emit_observations("observations", document["observations"], 4))
    bodies = "\n\n".join(declarations)
    return f"""-- Generated from the certified ACL2 8.7 logical physical read bodies.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "RM-LOW-64 fixture digest")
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
            (bodies, observations), book = read_world(args.checkout, args.emit.with_suffix(".export.log"),
                                                     "c3-export-rm-low-64", "rm-low-64.lisp")
            document = dict(book_sha256=book, definitions=bodies, observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated logical physical read source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
