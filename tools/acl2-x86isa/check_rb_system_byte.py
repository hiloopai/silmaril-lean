#!/usr/bin/env python3
"""Check pinned LAS-TO-PAS and the translated system-view RB continuation."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_logical_schema import signature
from check_status_accessors import ROOT, call, object_term, quote, same, sym
from check_step import names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-rb-system-byte/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/SystemByteRead/Source.lean"
PIN = "fa975e31af4978015c6ca40fa0997965338d9da4c083f2e69915fa7d72165c4b"


def project_system(sig, raw):
    count, address, access, state = sig[2]
    binder, *args = raw
    operator, local, body = binder
    same(operator, sym("COMMON-LISP", "LAMBDA"), "RB view lambda")
    same(args, [quote(sym("X86ISA", "RB")), access, address, count, state], "RB view actuals")
    same(local, [sym("ACL2", "__FUNCTION__"), access, address, count, state], "RB view formals")
    op, test, app, system = body
    same((op, test, app), (sym("COMMON-LISP", "IF"), call("X86ISA:APP-VIEW", state),
                          call("X86ISA:RB-1", count, address, access, state)), "RB view split")
    same(system[1], call("X86ISA:LAS-TO-PAS", count, address, access, state), "RB translation call")
    return system


def generate(document):
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    declarations = []
    for (name, lean), (sig, raw) in zip(
            (("LAS-TO-PAS", "las"), ("RB", "system")), document["definitions"], strict=True):
        identity = ("X86ISA", name)
        node = nodes[identity]
        same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                       node["stobj_function"]), identity, "declaration signature")
        encoded = json.dumps([sig[2], raw], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{name} translated body")
        body = project_system(sig, raw) if lean == "system" else raw
        declarations.append(f"def {lean}Formals : List Name := {names(formals(sig[2]))}\n"
                            f"def {lean} : Raw :=\n  {term(body)}\n")
    rows = document["observations"]
    same(bool(rows) and all(len(row) == 6 for row in rows), True, "native system-view rows")
    cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
    declarations.append(f"def observations : List ({' × '.join(['Object'] * 6)}) := [\n{cases}]\n")
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned system-view byte-read fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "RB system-view fixture digest")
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
                "c3-export-rb-system-byte", "rb-system-byte.lisp")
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
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated system-view source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
