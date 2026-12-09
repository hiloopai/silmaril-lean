#!/usr/bin/env python3
"""Check four pinned packed prefix setters and their logical Bitops helper."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_logical_schema import signature
from check_status_accessors import NIL, ROOT, object_term, same
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-packed-prefix-setters/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/PackedSetters/Source.lean"
PIN = "57d7016346100260f3bb1f50d27b1925cbb8fe9de41fa9b5cfa5a24d02027b6a"
DECLARATIONS = (
    ("X86ISA", "!EVEX-PREFIXES->BYTE0$INLINE", 2, "evexByte0"),
    ("X86ISA", "!EVEX-PREFIXES->BYTE1$INLINE", 2, "evexByte1"),
    ("X86ISA", "!VEX-PREFIXES->BYTE0$INLINE", 2, "vexByte0"),
    ("X86ISA", "!VEX-PREFIXES->BYTE1$INLINE", 2, "vexByte1"),
    ("X86ISA", "8BITS-FIX", 1, "byteFix"),
    ("X86ISA", "EVEX-PREFIXES-FIX$INLINE", 1, "evexFix"),
    ("X86ISA", "VEX-PREFIXES-FIX$INLINE", 1, "vexFix"),
    ("BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE", 4, "partInstall"),
    ("ACL2", "LOGMASK$INLINE", 1, "logmask"),
    ("ACL2", "IFIX", 1, "ifix"),
    ("ACL2", "NFIX", 1, "nfix"),
)


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "packed setter declaration count")
    for (package, spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = package, spelling
        same(signature(sig, arity, [NIL] * arity, [NIL], NIL), identity, "packed setter identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), nodes[identity]["body_sha256"], f"translated body for {spelling}")


def generate(document):
    check(document)
    definitions = []
    for (_, _, _, lean), (sig, body) in zip(DECLARATIONS, document["definitions"], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(sig[0]))}
def {lean}Formals : List Name := {names(formals(sig[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    for key, lean, count in (("observations", "observations", 6),
                             ("install_observations", "installObservations", 5)):
        rows = document[key]
        same(all(len(row) == count for row in rows), True, f"complete {key}")
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        types = " × ".join(["Object"] * count)
        definitions.append(f"def {lean} : List ({types}) := [\n{samples}]\n")
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical packed prefix setter fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "packed setter fixture digest")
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
            (definitions, observations, install_observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-packed-prefix-setters", "packed-prefix-setters.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN, definitions=definitions,
                            observations=observations, install_observations=install_observations)
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated packed setter source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
