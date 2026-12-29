#!/usr/bin/env python3
"""Check the certified RME08 permission branch with its continuation supplied."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_logical_schema import signature
from check_status_accessors import ROOT, object_term, same, sym
from check_step import names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-rme08-read-permission/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/ReadPermission/Source.lean"
PIN = "0c89ea1292a612c6b6e8e6100e2101514207861ecdaae6f11f385e61a6a6e27e"
ROOT_NAME = ("X86ISA", "RME08$INLINE")
DEPENDENCIES = (
    (("X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->R$INLINE"), "descriptorR"),
    (("X86ISA", "CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"), "descriptorFix"),
    (("COMMON-LISP", "/="), "numericNotEqual"),
)
SUPPLIED = sym("ACL2", "C3-READ-CONTINUATION")


def project_permission(sig, body):
    mode, _address, segment, access, state = sig[2]
    operator, test, rejected, _continuation = body
    same(operator, sym("COMMON-LISP", "IF"), "RME08 permission branch")
    same(SUPPLIED not in sig[2], True, "fresh continuation name")
    return [mode, segment, access, state], test, [*sig[2], SUPPLIED], rejected


def generate(document):
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}

    def check(identity, sig, raw):
        node = nodes[identity]
        same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                       node["stobj_function"]), identity, "declaration signature")
        encoded = json.dumps([sig[2], raw], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{identity[1]} translated body")

    def emit(lean, scope, raw):
        return (f"def {lean}Formals : List Name := {names(formals(scope))}\n"
                f"def {lean} : Raw :=\n  {term(raw)}\n")

    root, *dependencies = document["definitions"]
    check(ROOT_NAME, *root)
    scope, test, projected, rejected = project_permission(*root)
    supplied = term(SUPPLIED)
    declarations = [
        emit("denied", scope, test),
        f"def guardedFormals : List Name := {names(formals(projected))}\n"
        f"def guarded : Raw :=\n  .ite denied\n    ({term(rejected, indent='    ')})\n    ({supplied})\n",
    ]
    for (identity, lean), (sig, raw) in zip(DEPENDENCIES, dependencies, strict=True):
        check(identity, sig, raw)
        declarations.append(emit(lean, sig[2], raw))
    observations = document["observations"]
    same(bool(observations) and all(len(row) == 8 for row in observations),
         True, "native permission result rows")
    cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in observations)
    declarations.append(
        f"def observations : List ({' × '.join(['Object'] * 8)}) := [\n{cases}]\n"
    )
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned RME08 permission fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "RME08 permission fixture digest")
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
            (definitions, observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-rme08-read-permission", "rme08-read-permission.lisp")
            document = dict(book_sha256=book, closure_sha256=closure.PIN,
                            definitions=definitions, observations=observations)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated RME08 permission source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
