#!/usr/bin/env python3
"""Reproduce and lower the persistent TLB writer and selected field fix."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_object_order as order
from check_cache_lookup import check_signature, emit_body, emit_observations, raw_digest
from check_status_accessors import ROOT, call, field_default, functions, quote, same, sym
from check_x86_run import symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-tlb-writer/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/TlbWriter/Source.lean"
PIN = "50b9c918b4f597cba927f817b8dba32fcb5846fecb6d93484a5b67087d5e0df1"
FIELD = sym("KEYWORD", "TLB")
DISPATCHER = ("X86ISA", "X86-ELEM-FIX")
DEFINITIONS = {"write": ("X86ISA", "!TLB"), "writeA": ("X86ISA", "!TLB$A"),
               "fix": ("X86ISA", "TLB-FIX")}


def project_fix(sig, body):
    key, _ = sig[2]
    while isinstance(body, list) and body[0] == sym("COMMON-LISP", "IF"):
        _, test, yes, body = body
        same(test[:2], [sym("COMMON-LISP", "EQL"), key], "element-fix discriminant")
        if test[2] == quote(FIELD):
            return [sig, test, yes]
    raise ValueError("certified dispatch is missing the TLB arm")


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    order_fixture = order.FIXTURE.read_bytes()
    same(sha256(order_fixture).hexdigest(), order.EXPORT_SHA256, "persistent record default fixture")
    defaults = functions(json.loads(order_fixture))
    same(field_default(defaults, FIELD), FIELD, "persistent TLB default")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    declarations = []
    for (label, ident), (sig, body) in zip(DEFINITIONS.items(), document["definitions"], strict=True):
        same(raw_digest(sig, body), check_signature(sig, ident, nodes), f"{label} translated body digest")
        declarations.append(emit_body(label, sig[2], body))
    sig, digest = document["dispatcher"]
    same(digest, check_signature(sig, DISPATCHER, nodes), "element-fix dispatcher digest")
    branch_sig, test, fix = document["branch"]
    same(branch_sig, sig, "selected fix signature")
    key, value = sig[2]
    same(test, call("EQL", key, quote(FIELD)), "selected TLB fix discriminator")
    same(fix, call("X86ISA:TLB-FIX", value), "selected TLB fix call")
    declarations.append(emit_body("fixCase", [value], fix))
    declarations.append(emit_observations("observations", document["observations"], 4))
    bodies = "\n\n".join(declarations)
    return f"""-- Generated from the pinned persistent TLB writer fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "TLB writer fixture digest")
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
            ((definitions, (sig, body), branch, rows), book) = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-tlb-writer", "tlb-writer.lisp")
            same(branch, project_fix(sig, body), "native selected TLB fix projection")
            document = dict(book_sha256=book, definitions=definitions,
                            dispatcher=[sig, raw_digest(sig, body)], branch=branch, observations=rows)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated TLB writer source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
