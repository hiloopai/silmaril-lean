#!/usr/bin/env python3
"""Check the translated mode and null-selector dispatch with supplied results."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_segment_interval as interval
from check_logical_schema import signature
from check_status_accessors import ROOT, call, object_term, quote, same, sym
from check_step import names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-address-mode-dispatch/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/AddressModeDispatch/Source.lean"
PIN = "4462b91e27b324fd4bef9917462f91898da9e24ecc99cbb46c0d6e6c309fd5c8"
DECLARATIONS = (
    ("X86ISA", "SEG-VISIBLEI", "visible"),
    ("X86ISA", "SEG-VISIBLEI$A", "visibleA"),
    ("COMMON-LISP", "=", "numericEqual"),
)
WIDE = sym("ACL2", "C3-WIDE-RESULT")
COMPAT = sym("ACL2", "C3-COMPAT-RESULT")
OBSERVATIONS = (("dispatchCases", 6), ("readerCases", 3))


def project_dispatch(sig, body):
    mode, _, segment, _, state = sig[2]
    op, wide_test, _, rest = body
    same((op, wide_test), (interval.IF, call("EQL", mode, quote(0))), "64-bit branch")
    op, compat_test, compatibility, fallback = rest
    same((op, compat_test), (interval.IF, call("EQL", mode, quote(1))), "compatibility branch")
    op, selector_test, rejected, _ = compatibility
    same(op, interval.IF, "compatibility selector gate")
    return [mode, segment, state, WIDE, COMPAT], [
        op, wide_test, WIDE, [op, compat_test, [op, selector_test, rejected, COMPAT], fallback]]


def generate(document):
    parent = interval.read_pinned(interval.FIXTURE.read_bytes())
    interval.generate(parent)
    same(document["parent_sha256"], interval.PIN, "pinned address source")
    same(document["book_sha256"], parent["book_sha256"], "certified machine book digest")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    declarations = []

    def emit(lean, scope, raw):
        return f"def {lean}Formals : List Name := {names(formals(scope))}\ndef {lean} : Raw :=\n  {term(raw)}\n"

    declarations.append(emit("dispatch", *project_dispatch(*parent["definitions"][0])))
    for (pkg, name, lean), (sig, raw) in zip(DECLARATIONS, document["definitions"], strict=True):
        node = nodes[pkg, name]
        same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                       node["stobj_function"]), (pkg, name), "declaration signature")
        encoded = json.dumps([sig[2], raw], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{name} translated body")
        declarations.append(emit(lean, sig[2], raw))

    for lean, arity in OBSERVATIONS:
        rows = document[lean]
        same(bool(rows) and all(len(row) == arity for row in rows), True, f"{lean} result rows")
        cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        declarations.append(f"def {lean} : List ({' × '.join(['Object'] * arity)}) := [\n{cases}]\n")
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned EA-TO-LA mode and selector fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "address dispatch fixture digest")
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
            ((parent, *definitions), dispatch, reads), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-address-mode-dispatch", "address-mode-dispatch.lisp")
            pinned = interval.read_pinned(interval.FIXTURE.read_bytes())
            same(parent, pinned["definitions"][0], "native complete address translation")
            document = dict(book_sha256=book, parent_sha256=interval.PIN, definitions=definitions,
                            dispatchCases=dispatch, readerCases=reads)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated address dispatch source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
