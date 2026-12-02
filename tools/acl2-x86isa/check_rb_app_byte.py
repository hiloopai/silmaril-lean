#!/usr/bin/env python3
"""Check the pinned length-one application-view path from RML08 through RB."""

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

FIXTURE = ROOT / "corpus/acl2/x86-rb-app-byte/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/AppByteRead/Source.lean"
PIN = "9bc76a25c36c780df180ba217888822fda3dfc66935096bf1d0f70fb0051ff38"
DECLARATIONS = (
    ("RML08", None), ("RB", "rb"), ("RB-1", "rb1"), ("RVM08$INLINE", "rvm"), ("N48$INLINE", "n48"),
)
SUPPLIED = sym("ACL2", "C3-SYSTEM-RESULT")


def project_rb(sig, raw):
    count, address, access, state = sig[2]
    binder, *args = raw
    operator, local, body = binder
    same(operator, sym("COMMON-LISP", "LAMBDA"), "RB application lambda")
    same(args, [quote(sym("X86ISA", "RB")), access, address, count, state], "RB lambda actuals")
    same(local, [sym("ACL2", "__FUNCTION__"), access, address, count, state], "RB lambda formals")
    test_op, test, app, _system = body
    same((test_op, test, app),
         (sym("COMMON-LISP", "IF"), call("X86ISA:APP-VIEW", state),
          call("X86ISA:RB-1", count, address, access, state)),
         "RB application branch")
    same(SUPPLIED not in local, True, "fresh system-result name")
    return [*sig[2], SUPPLIED], [
        [operator, [*local, SUPPLIED], [test_op, test, app, SUPPLIED]], *args, SUPPLIED,
    ]


def generate(document):
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    declarations = []
    for (name, lean), (sig, raw) in zip(DECLARATIONS, document["definitions"], strict=True):
        identity = ("X86ISA", name)
        node = nodes[identity]
        same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                       node["stobj_function"]), identity, "declaration signature")
        encoded = json.dumps([sig[2], raw], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{name} translated body")
        if lean is None:
            same(raw, call("X86ISA:RB", quote(1), *sig[2]), "RML08 length-one call")
        else:
            scope, body = project_rb(sig, raw) if lean == "rb" else (sig[2], raw)
            declarations.append(f"def {lean}Formals : List Name := {names(formals(scope))}\n"
                                f"def {lean} : Raw :=\n  {term(body)}\n")
    rows = document["observations"]
    same(bool(rows) and all(len(row) == 7 for row in rows), True, "native byte result rows")
    cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
    declarations.append(f"def observations : List ({' × '.join(['Object'] * 7)}) := [\n{cases}]\n")
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned application-view byte-read fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "RB application-view fixture digest")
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
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-rb-app-byte", "rb-app-byte.lisp")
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
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated byte-read source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
