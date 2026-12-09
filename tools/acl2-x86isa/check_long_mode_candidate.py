#!/usr/bin/env python3
"""Check the certified 64-bit address candidate and mode-zero bounds branch."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_operation_mode as mode
import check_segment_interval as interval
from check_logical_schema import signature
from check_status_accessors import ROOT, call, object_term, quote, same, sym
from check_step import names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-long-mode-candidate/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/LongModeCandidate/Source.lean"
PIN = "efcd07a68cd1eb8ac9ed76351e5c87861709dc484693764bd30aab5bc66f9d66"
DECLARATIONS = (
    ("X86ISA", "SEGMENT-BASE-AND-BOUNDS$INLINE", "bounds"),
    ("X86ISA", "N64$INLINE", "unsigned64"),
    ("X86ISA", "I64$INLINE", "signed64"),
    ("ACL2", "HIDE", "hide"),
)
SUPPLIED = sym("ACL2", "C3-BOUNDS")
OBSERVATIONS = (("candidateCases", 4), ("boundsCases", 3))


def project_candidate(sig, body):
    proc_mode, effective, segment, _, state = sig[2]
    operator, mode_test, final, _ = body
    same((operator, mode_test), (interval.IF, call("EQL", proc_mode, quote(0))),
         "64-bit branch selector")
    final_binder, argument = final
    same(final_binder[:2], [interval.LAMBDA, [sym("X86ISA", "LIN-ADDR")]],
         "64-bit result binder")
    operator, test, selected, unchanged = argument
    same((operator, unchanged), (interval.IF, effective), "ordinary candidate result")
    binder, bounds, address = selected
    same((bounds, address),
         (call("X86ISA:SEGMENT-BASE-AND-BOUNDS$INLINE", quote(0), segment, state), effective),
         "64-bit bounds call")
    same(binder[:2], [interval.LAMBDA, [sym("ACL2", "MV"), effective]],
         "64-bit bounds receiver")
    return [effective, segment, SUPPLIED], [operator, test, [binder, SUPPLIED, address], unchanged]


def project_bounds(sig, body):
    proc_mode, segment, state = sig[2]
    operator, test, wide, _ = body
    same((operator, test), (interval.IF, call("EQL", proc_mode, quote(0))), "64-bit bounds branch")
    return [segment, state], wide


def generate(document):
    parent = interval.read_pinned(interval.FIXTURE.read_bytes())
    interval.generate(parent)
    same(document["parent_sha256"], interval.PIN, "pinned address source")
    same(document["book_sha256"], parent["book_sha256"], "certified machine book digest")
    same(document["operation_mode_sha256"], mode.PIN, "pinned MSRI source")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    declarations = []

    def emit(lean, scope, raw):
        return f"def {lean}Formals : List Name := {names(formals(scope))}\ndef {lean} : Raw :=\n  {term(raw)}\n"

    declarations.append(emit("candidate", *project_candidate(*parent["definitions"][0])))
    for (pkg, name, lean), (sig, raw) in zip(DECLARATIONS, document["definitions"], strict=True):
        node = nodes[pkg, name]
        same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                       node["stobj_function"]), (pkg, name), "declaration signature")
        encoded = json.dumps([sig[2], raw], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{name} translated body")
        scope, body = project_bounds(sig, raw) if lean == "bounds" else (sig[2], raw)
        declarations.append(emit(lean, scope, body))

    for lean, arity in OBSERVATIONS:
        rows = document[lean]
        same(bool(rows) and all(len(row) == arity for row in rows), True, f"{lean} result rows")
        cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        declarations.append(f"def {lean} : List ({' × '.join(['Object'] * arity)}) := [\n{cases}]\n")
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned 64-bit address candidate fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "64-bit address candidate fixture digest")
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
            (rows, candidates, bounds), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-long-mode-candidate", "long-mode-candidate.lisp")
            parent, *definitions, msr, msr_a = rows
            pinned = interval.read_pinned(interval.FIXTURE.read_bytes())
            same(parent, pinned["definitions"][0], "native complete address translation")
            mode_rows = mode.read_pinned(mode.FIXTURE.read_bytes())["definitions"]
            same([msr, msr_a], mode_rows[2:4], "native public and logical MSRI")
            document = dict(book_sha256=book, parent_sha256=interval.PIN,
                            operation_mode_sha256=mode.PIN, definitions=definitions,
                            candidateCases=candidates, boundsCases=bounds)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            data = FIXTURE.read_bytes()
            generated = generate(read_pinned(data))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated long-mode address source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
