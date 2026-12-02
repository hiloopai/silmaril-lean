#!/usr/bin/env python3
"""Check the selected persistent writer path and lower its translated bodies."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_app_view as app_view
import check_boolean_readers as boolean
from check_status_accessors import ROOT, object_term, same
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-logical-schema/inhibit-writer-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/InhibitWriter/Source.lean"
PIN = "61b461212a52a5d7c53960126c7b78081eb95ccbfa282a892f473b48668cecc2"
HELPERS = ("XW", "X86REC-SET", "X86-ELEM-FIX-TOP")
LABELS = ("write", "writeA", "xw", "setRecord", "fixTop")


def check(document):
    inhibit_data = boolean.INHIBIT_FIXTURE.read_bytes()
    boolean.read_inhibit_pinned(inhibit_data)
    inhibit = json.loads(inhibit_data)
    same(document["inhibit_sha256"], boolean.INHIBIT_PIN, "inhibit reader pin")
    same(document["book_sha256"], inhibit["book_sha256"], "certified machine book digest")
    app_data = app_view.FIXTURE.read_bytes()
    app_view.read_pinned(app_data)
    helpers = {symbol(row[0][0]): row for row in json.loads(app_data)["definitions"]}
    expected = inhibit["inhibit"][3][2:] + [helpers["X86ISA", spelling] for spelling in HELPERS]
    same(document["definitions"], expected, "pinned inhibit writer bodies, signatures and guards")
    return expected, document["samples"]


def generate(document):
    definitions, samples = check(document)
    lowered = []
    for lean, (signature, body, _) in zip(LABELS, definitions, strict=True):
        lowered.append(f"""def {lean}Name : Name := {name(symbol(signature[0]))}
def {lean}Formals : List Name := {names(formals(signature[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    observations = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in samples)
    return """-- Generated from the pinned inhibit-writer fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Source

open Standard Translated

""" + "\n".join(lowered) + f"""
def observations : List (Object × Object × Object) := [
{observations}]

end Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "inhibit writer fixture digest")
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
            (definitions, samples), book_hash = read_world(args.checkout, args.emit.with_suffix(".export.log"),
                                                            "c3-export-inhibit-writer", "boolean-readers.lisp")
            document = dict(book_sha256=book_hash, inhibit_sha256=boolean.INHIBIT_PIN,
                            definitions=definitions, samples=samples)
            check(document)
            metadata = [f'  "{key}": {json.dumps(document[key])}' for key in ("book_sha256", "inhibit_sha256")]
            for key in ("definitions", "samples"):
                rows = ",\n".join("    " + json.dumps(row, separators=(",", ":")) for row in document[key])
                metadata.append(f'  "{key}": [\n{rows}\n  ]')
            args.emit.write_text("{\n" + ",\n".join(metadata) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated inhibit writer source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
