#!/usr/bin/env python3
"""Reproduce and lower the source-local address and flag inputs for the cache key."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_cache_key_binder import key_actual
from check_cache_lookup import (ADDRESS, KEY, LAMBDA, MISS, PARENT, QUOTE, STATE,
                                check_signature, emit_body, emit_observations,
                                lambda_application, raw_digest)
from check_status_accessors import ROOT, call, quote, same, sym
from check_step import names
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-translation-key-inputs/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/TranslationKeyInputs/Source.lean"
PIN = "281f327aac1eed0b98b6e2fe5fccba8b7d836af015de38d45d86ac92c815f38d"
DEFINITIONS = {
    "rflags": ("X86ISA", "RFLAGS"),
    "rflagsA": ("X86ISA", "RFLAGS$A"),
    "rflagsFix": ("X86ISA", "RFLAGSBITS-FIX$INLINE"),
    "acBit": ("X86ISA", "RFLAGSBITS->AC$INLINE"),
    "nxeBit": ("X86ISA", "IA32_EFERBITS->NXE$INLINE"),
}
EFER, AC, NXE, VPN = (sym("X86ISA", name) for name in ("IA32-EFER", "AC", "NXE", "VPN"))
LOCALS = [ADDRESS, EFER, AC, NXE, VPN]
LOCAL_SCOPES = {
    "address": [ADDRESS], "efer": [STATE], "ac": [STATE], "nxe": [EFER], "vpn": [ADDRESS],
}
REMAINING = [sym("X86ISA", name) for name in
             ("WP", "SMEP", "SMAP", "IMPLICIT-SUPERVISOR-ACCESS", "R-W-X", "CPL")]


def paths_to_key(raw, actual, path=()):
    if not isinstance(raw, list) or not raw or raw[0] == QUOTE:
        return
    head = raw[0]
    if isinstance(head, list) and head and head[0] == LAMBDA:
        bindings, body = lambda_application(raw)
        chain = (*path, bindings)
        if bindings.get(symbol(KEY)) == actual:
            yield chain
        yield from paths_to_key(body, actual, chain)
        children = raw[1:]
    else:
        children = raw
    for child in children:
        yield from paths_to_key(child, actual, path)


def project_inputs(body):
    (chain,) = paths_to_key(body, key_actual(body))
    selected = []
    for bindings in chain:
        same(bindings.get(symbol(STATE), STATE), STATE, "state forwarding to key")
        for name in LOCALS:
            value = bindings.get(symbol(name), name)
            if value != name:
                selected.append((name, value))
    same([name for name, _ in selected], LOCALS, "source-local input order")
    return [value for _, value in selected]


def expected_actuals():
    low48 = call("ACL2:LOGHEAD$INLINE", quote(48), ADDRESS)
    return [
        call("ACL2:LOGEXT", quote(48), low48),
        call("X86ISA:N12$INLINE", call("X86ISA:MSRI", quote(0), STATE)),
        call("X86ISA:RFLAGSBITS->AC$INLINE", call("X86ISA:RFLAGS", STATE)),
        call("X86ISA:IA32_EFERBITS->NXE$INLINE", EFER),
        call("ACL2:LOGTAIL$INLINE", quote(12), low48),
    ]


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, digest = document["parent"]
    same(digest, check_signature(sig, PARENT, nodes), "translation body digest")
    same(len(document["definitions"]), len(DEFINITIONS), "input definition count")
    declarations = []
    for (label, ident), (sig, body) in zip(DEFINITIONS.items(), document["definitions"], strict=True):
        same(raw_digest(sig, body), check_signature(sig, ident, nodes), f"{label} translated body digest")
        declarations.append(emit_body(label, sig[2], body))
    actuals = document["actuals"]
    same(actuals, expected_actuals(), "translated local input actuals")
    for (label, scope), body in zip(LOCAL_SCOPES.items(), actuals, strict=True):
        declarations.append(emit_body(label, scope, body))
    declarations.append(emit_observations("observations", document["observations"], 8))
    bodies = "\n\n".join(declarations)
    scope = names(formals([ADDRESS, *REMAINING, STATE, MISS]))
    return f"""-- Generated from the pinned address and flag inputs to the translation key.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Source

open Standard Translated

{bodies}

def selectFormals : List Name := {scope}

def checkedBinderName : Name := ⟨"ACL2", "C3-CHECKED-CACHE-KEY-BINDER"⟩

def select : Raw :=
  let remaining := [.var ⟨"X86ISA", "WP"⟩, .var ⟨"X86ISA", "SMEP"⟩, .var ⟨"X86ISA", "SMAP"⟩]
  let supervisor := Raw.var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩
  let access := Raw.var ⟨"X86ISA", "R-W-X"⟩
  let cpl := Raw.var ⟨"X86ISA", "CPL"⟩
  let state := Raw.var ⟨"X86ISA", "X86"⟩
  let miss := Raw.var ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩
  let readNxe := Raw.lambda nxeFormals nxe (RawArgs.ofList [efer])
  .lambda selectFormals
    (.call checkedBinderName
      (RawArgs.ofList ([.var ⟨"X86ISA", "LIN-ADDR"⟩] ++ remaining ++
        [ac, readNxe, supervisor, access, cpl, vpn, state, miss])))
    (RawArgs.ofList ([address] ++ remaining ++ [supervisor, access, cpl, state, miss]))

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "translation key-input fixture digest")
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
                "c3-export-translation-key-inputs", "translation-key-inputs.lisp")
            same(actuals, project_inputs(body), "native local key input projection")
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
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated key-input source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
