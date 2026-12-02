#!/usr/bin/env python3
"""Reproduce the remaining certified translation key-input equations."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_cache_key_binder import key_actual
from check_cache_lookup import (ADDRESS, MISS, PARENT, STATE, check_signature,
                                emit_body, raw_digest)
from check_status_accessors import ROOT, call, object_term, quote, same, sym
from check_step import names
from check_translation_key_inputs import paths_to_key, project_inputs
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-translation-remaining-inputs/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/TranslationRemainingInputs/Source.lean"
PIN = "8a3a42e7b6a33ef98983c0eac7e220470e2ed393d99e33cbd45d4bf22fca1d5b"
DEFINITIONS = {
    "memberEqual": ("ACL2", "MEMBER-EQUAL"),
    **{label: ("X86ISA", name) for label, name in [
        ("ctr", "CTRI"), ("ctrA", "CTRI$A"),
        ("supervisor", "IMPLICIT-SUPERVISOR-ACCESS"), ("supervisorA", "IMPLICIT-SUPERVISOR-ACCESS$A"),
        ("n22", "N22$INLINE"), ("cr0Fix", "CR0BITS-FIX$INLINE"), ("cr4Fix", "CR4BITS-FIX$INLINE"),
        ("wpBit", "CR0BITS->WP$INLINE"), ("smepBit", "CR4BITS->SMEP$INLINE"),
        ("smapBit", "CR4BITS->SMAP$INLINE"), ("selectorFix", "SEGMENT-SELECTORBITS-FIX"),
        ("rpl", "SEGMENT-SELECTORBITS->RPL$INLINE"),
    ]},
}
ACCESS, SUPERVISOR, CR0, CR4, CPL, WP, SMEP, SMAP = (
    sym("X86ISA", name) for name in ("R-W-X", "IMPLICIT-SUPERVISOR-ACCESS", "CR0", "CR4",
                                   "CPL", "WP", "SMEP", "SMAP"))
LOCAL_SCOPES = [
    ("access", ACCESS, [ACCESS]), ("supervisorRead", SUPERVISOR, [STATE]),
    ("cr0", CR0, [STATE]), ("cr4", CR4, [STATE]),
    ("cpl", CPL, [SUPERVISOR, STATE]), ("supervisorBit", SUPERVISOR, [SUPERVISOR]),
    ("wp", WP, [CR0]), ("smep", SMEP, [CR4]), ("smap", SMAP, [CR4]),
]


def project_remaining(body):
    # Recheck that the earlier published input projection follows the same binder path.
    project_inputs(body)
    (chain,) = paths_to_key(body, key_actual(body))
    tracked = {symbol(name): name for _, name, _ in LOCAL_SCOPES}
    selected = [(tracked[name], actual) for bindings in chain for name, actual in bindings.items()
                if name in tracked and actual != tracked[name]]
    same([name for name, _ in selected], [name for _, name, _ in LOCAL_SCOPES],
         "remaining translated local order")
    return [actual for _, actual in selected]


def expected_actuals():
    access_list = quote([sym("KEYWORD", name) for name in ("R", "W", "X")])
    return [
        call("IF", call("ACL2:MEMBER-EQUAL", ACCESS, access_list), ACCESS, quote(sym("KEYWORD", "R"))),
        call("X86ISA:IMPLICIT-SUPERVISOR-ACCESS", STATE),
        call("X86ISA:N32$INLINE", call("X86ISA:CTRI", quote(0), STATE)),
        call("X86ISA:N22$INLINE", call("X86ISA:CTRI", quote(4), STATE)),
        call("IF", SUPERVISOR, quote(0),
             call("X86ISA:SEGMENT-SELECTORBITS->RPL$INLINE",
                  call("X86ISA:SEG-VISIBLEI", quote(1), STATE))),
        call("IF", SUPERVISOR, quote(1), quote(0)),
        call("X86ISA:CR0BITS->WP$INLINE", CR0),
        call("X86ISA:CR4BITS->SMEP$INLINE", CR4),
        call("X86ISA:CR4BITS->SMAP$INLINE", CR4),
    ]


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, digest = document["parent"]
    same(digest, check_signature(sig, PARENT, nodes), "translation body digest")
    same(len(document["definitions"]), len(DEFINITIONS), "remaining input definition count")
    declarations = []
    for (label, ident), (sig, body) in zip(DEFINITIONS.items(), document["definitions"], strict=True):
        same(raw_digest(sig, body), check_signature(sig, ident, nodes), f"{label} translated body digest")
        declarations.append(emit_body(label, sig[2], body))
    actuals = document["actuals"]
    same(actuals, expected_actuals(), "remaining translated input actuals")
    for (label, _, scope), body in zip(LOCAL_SCOPES, actuals, strict=True):
        declarations.append(emit_body(label, scope, body))
    rows = document["observations"]
    same(bool(rows) and all(len(row) == 6 and len(row[4]) == 6 for row in rows),
         True, "remaining input observation rows")
    cases = ",\n".join("  (" + ", ".join([*map(object_term, row[:4]),
        "[" + ", ".join(map(object_term, row[4])) + "]", object_term(row[5])]) + ")" for row in rows)
    bodies = "\n\n".join(declarations)
    formals_in = names(formals([ADDRESS, ACCESS, STATE, MISS]))
    formals_locals = names(formals([SUPERVISOR, CR0, CR4]))
    return f"""-- Generated from the pinned remaining translation cache-key inputs.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Source

open Standard Translated

{bodies}

def checkedInputsName : Name := ⟨"ACL2", "C3-CHECKED-TRANSLATION-KEY-INPUTS"⟩
def selectFormals : List Name := {formals_in}
def select : Raw :=
  let linear := Raw.var ⟨"X86ISA", "LIN-ADDR"⟩
  let state := Raw.var ⟨"X86ISA", "X86"⟩
  let miss := Raw.var ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩
  .lambda (selectFormals ++ {formals_locals})
    (.call checkedInputsName
      (RawArgs.ofList [linear, wp, smep, smap, supervisorBit, .var ⟨"X86ISA", "R-W-X"⟩,
        cpl, state, miss]))
    (RawArgs.ofList [linear, access, state, miss, supervisorRead, cr0, cr4])

def observations : List (Object × Object × Object × Object × List Object × Object) := [
{cases}]

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "remaining translation input fixture digest")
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
            ((sig, body), definitions, actuals, rows), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-translation-remaining-inputs", "translation-remaining-inputs.lisp")
            same(actuals, project_remaining(body), "native remaining input projection")
            document = dict(book_sha256=book, parent=[sig, raw_digest(sig, body)], definitions=definitions,
                            actuals=actuals, observations=rows)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated remaining input source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
