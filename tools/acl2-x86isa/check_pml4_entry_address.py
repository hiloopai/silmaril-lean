#!/usr/bin/env python3
"""Pin the logical PML4 entry-address helper and first read binder."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_tlb as tlb
from check_cache_lookup import (ADDRESS, STATE, check_signature, emit_body, emit_observations,
                                lambda_application, raw_digest)
from check_status_accessors import ROOT, call, quote, same, sym
from check_x86_run import NIL, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-pml4-entry-address/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/Pml4EntryAddress/Source.lean"
PIN = "69f943906a96c3ff2dc264998ff53c2cf4d6039ef481666568fb0abf0fde421e"
PARENT = ("X86ISA", "IA32E-LA-TO-PA-PML4-TABLE")
HELPER = ("X86ISA", "PML4-TABLE-ENTRY-ADDR$INLINE")
READ = ("X86ISA", "RM-LOW-64")
BASE, ENTRY_ADDRESS, ENTRY = (sym("X86ISA", name)
                              for name in ("BASE-ADDR", "P-ENTRY-ADDR", "ENTRY"))
LAMBDA = sym("COMMON-LISP", "LAMBDA")


def bindings_at(raw, name):
    bindings, body = lambda_application(raw)
    for formal, actual in bindings.items():
        if formal == symbol(name):
            continue
        same(actual, ["symbol", *formal], f"{name[2]} binder forwarding")
    return bindings[symbol(name)], body


def project_read(raw):
    _, body = lambda_application(raw)
    op, test, active, _ = body
    same([op, test], [sym("COMMON-LISP", "IF"), call("NOT", call("X86ISA:APP-VIEW", STATE))],
         "PML4 application-view branch")
    projected = []
    for name in (ADDRESS, BASE, ENTRY_ADDRESS, ENTRY):
        actual, active = bindings_at(active, name)
        projected.append(actual)
    return projected


def expected_read():
    fix_linear = call("ACL2:LOGEXT", quote(48), call("ACL2:LOGHEAD$INLINE", quote(48), ADDRESS))
    fix_base = call("BITOPS:PART-INSTALL-WIDTH-LOW$INLINE", quote(0),
                    call("ACL2:LOGHEAD$INLINE", quote(52), BASE), quote(12), quote(0))
    return [fix_linear, fix_base, [sym(*HELPER), ADDRESS, BASE], [sym(*READ), ENTRY_ADDRESS, STATE]]


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    # Match the existing certified INTEGER-RANGE-P and UNSIGNED-BYTE-P bodies.
    tlb.checked_source(tlb.FIXTURE.read_bytes())
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, digest = document["parent"]
    same(digest, check_signature(sig, PARENT, nodes), "PML4 walk body digest")
    sig, digest = document["read"]
    same(digest, check_signature(sig, READ, nodes), "read operation body digest")
    sig, body = document["helper"]
    same(raw_digest(sig, body), check_signature(sig, HELPER, nodes), "entry-address helper body digest")
    same(sig[2], [ADDRESS, BASE], "entry-address helper formals")
    test = call("IF", call("ACL2:UNSIGNED-BYTE-P", quote(52), BASE),
                call("EQUAL", call("ACL2:LOGHEAD$INLINE", quote(12), BASE), quote(0)), quote(NIL))
    index = call("BITOPS:PART-SELECT-LOW-HIGH$INLINE", ADDRESS, quote(39), quote(47))
    address = call("BITOPS:PART-INSTALL-WIDTH-LOW$INLINE", index, BASE, quote(9), quote(3))
    same(body, call("IF", test, address, quote(0)), "entry-address guard and arithmetic")
    actuals = document["actuals"]
    same(actuals, expected_read(), "PML4 first read actuals")
    fix_linear, fix_base, entry_address, read = actuals
    # Close the selected prefix over the same normalized addresses and original state.
    read_binder = [[LAMBDA, [ENTRY_ADDRESS, STATE], read], entry_address, STATE]
    read_prefix = [[LAMBDA, [ADDRESS, BASE, STATE], read_binder], fix_linear, fix_base, STATE]
    declarations = [emit_body("address", sig[2], body),
                    emit_body("fixBase", [BASE], fix_base),
                    emit_body("read", [ADDRESS, BASE, STATE], read_prefix),
                    emit_observations("observations", document["observations"], 7)]
    bodies = "\n\n".join(declarations)
    return f"""-- Generated from the pinned logical PML4 entry-address and read binders.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "PML4 entry-address fixture digest")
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
            (((sig, raw), helper, (reader_sig, reader_raw)), actuals, rows), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-pml4-entry-address", "pml4-entry-address.lisp")
            same(actuals, project_read(raw), "native first read binder projection")
            document = dict(book_sha256=book, parent=[sig, raw_digest(sig, raw)],
                            read=[reader_sig, raw_digest(reader_sig, reader_raw)], helper=helper,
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
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated PML4 entry-address source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
