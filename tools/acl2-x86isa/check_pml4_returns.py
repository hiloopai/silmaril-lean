#!/usr/bin/env python3
"""Pin and lower the logical PML4 fault and post-PDPT return slices."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_cache_lookup import check_signature, emit_body, emit_observations, lambda_application, raw_digest
from check_status_accessors import ROOT, call, quote, same, sym
from check_x86_run import NIL, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-pml4-returns/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/Pml4Returns/Source.lean"
PIN = "fd1e5a2c0ff497b9bc2122e5a624fcb4bcc5bb7c809ce2b23f1dde7f9a68c46a"
PARENT = ("X86ISA", "IA32E-LA-TO-PA-PML4-TABLE")
LAMBDA = sym("COMMON-LISP", "LAMBDA")
MV = sym("ACL2", "MV")
TYPED_ADDRESS = sym("ACL2", "(THE (UNSIGNED-BYTE 52) P-ADDR)")
ENTRY, ADDR, MARK, STATE, VAL, FLAG, PADDR, ACCESSED = (
    sym("X86ISA", name) for name in
    ("ENTRY", "P-ENTRY-ADDR", "MARKING-VIEW?", "X86", "VAL", "FLAG", "P-ADDR", "ACCESSED"))


def application(formals, body, *actuals):
    return [[LAMBDA, formals, body], *actuals]


def mv(index):
    return call("ACL2:MV-NTH", quote(index), MV)


def project(body):
    _, view = lambda_application(body)
    same(view[:2], [sym("COMMON-LISP", "IF"), call("NOT", call("X86ISA:APP-VIEW", STATE))],
         "PML4 view gate")
    system = view[2]
    # Follow the translated bindings from the address fix through the permission call.
    for _ in range(9):
        _, system = lambda_application(system)
    permission, branch = lambda_application(system)
    same(branch[:2], [sym("COMMON-LISP", "IF"), sym("X86ISA", "FAULT-FLG")],
         "PML4 fault condition")
    same(permission[("X86ISA", "FAULT-FLG")], mv(0), "PML4 permission flag")
    fault = application([VAL, STATE, ENTRY, ADDR, MARK], branch[2],
                        permission[symbol(VAL)], permission[symbol(STATE)], ENTRY, ADDR, MARK)
    _, next_scope = lambda_application(branch[3])
    next_bindings, finish = lambda_application(next_scope)
    same(list(next_bindings), list(map(symbol, [MV, ADDR, MARK])), "PML4 next call binders")
    same(next_bindings[symbol(MV)][0], sym("X86ISA", "IA32E-LA-TO-PA-PAGE-DIR-PTR-TABLE"),
         "PML4 next call identity")
    same([next_bindings[symbol(ADDR)], next_bindings[symbol(MARK)]], [ADDR, MARK],
         "PML4 next continuation forwarding")
    return [fault, application([MV, ADDR, MARK], finish, MV, ADDR, MARK)]


def triple(flag, value, state):
    return call("CONS", flag, call("CONS", value, call("CONS", state, quote(NIL))))


def expected_projections():
    write = call("X86ISA:WM-LOW-64", ADDR, call("X86ISA:SET-ACCESSED-BIT", ENTRY), STATE)
    maybe_mark = application([ACCESSED, STATE, ENTRY, ADDR],
                             call("IF", call("EQUAL", ACCESSED, quote(0)), write, STATE),
                             call("X86ISA:ACCESSED-BIT", ENTRY), STATE, ENTRY, ADDR)
    fault_state = call("IF", call("IF", MARK, call("EQUAL", call("X86ISA:PAGE-PRESENT", ENTRY), quote(1)),
                                  quote(NIL)), maybe_mark, STATE)
    fault = application([VAL, STATE, ENTRY, ADDR, MARK],
                        application([STATE, VAL], triple(quote(sym("X86ISA", "PAGE-FAULT")), VAL, STATE),
                                    fault_state, VAL),
                        mv(1), mv(2), ENTRY, ADDR, MARK)
    post_state = call("IF", MARK, maybe_mark, STATE)
    result = call("IF", FLAG, triple(FLAG, quote(0), STATE), triple(quote(NIL), PADDR, STATE))
    close = application([STATE, PADDR, FLAG], result, post_state, PADDR, FLAG)
    reread = application([ENTRY, FLAG, PADDR, ADDR, STATE, MARK], close,
                         call("X86ISA:RM-LOW-64", ADDR, STATE), FLAG, PADDR, ADDR, STATE, MARK)
    physical = application([PADDR, MARK, FLAG, STATE, ADDR], reread,
                           TYPED_ADDRESS, MARK, FLAG, STATE, ADDR)
    unpack = application([FLAG, TYPED_ADDRESS, STATE, ADDR, MARK], physical,
                         mv(0), mv(1), mv(2), ADDR, MARK)
    return [fault, application([MV, ADDR, MARK], unpack, MV, ADDR, MARK)]


def generate(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    sig, digest = document["parent"]
    same(digest, check_signature(sig, PARENT, nodes), "PML4 parent body digest")
    fault, finish = document["projections"]
    expected_fault, expected_finish = expected_projections()
    same(fault, expected_fault, "PML4 fault return and state threading")
    same(finish, expected_finish, "PML4 post-PDPT return and state threading")
    bodies = "\n\n".join([
        emit_body("fault", [ENTRY, ADDR, MARK, MV], fault),
        emit_body("finish", [ADDR, MARK, MV], finish),
        emit_observations("faultObservations", document["faultCases"], 5),
        emit_observations("finishObservations", document["finishCases"], 4),
    ])
    return f"""-- Generated from the certified ACL2 8.7 logical PML4 return slices.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Source

open Standard Translated

{bodies}

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "PML4 return fixture digest")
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
            ((sig, body), projections, faults, finishes), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"), "c3-export-pml4-returns", "pml4-returns.lisp")
            same(projections, project(body), "native PML4 return projection")
            document = dict(book_sha256=book, parent=[sig, raw_digest(sig, body)],
                            projections=projections, faultCases=faults, finishCases=finishes)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated PML4 return source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
