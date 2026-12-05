#!/usr/bin/env python3
"""Check the shared certified linear address input prefix with an explicit continuation."""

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

FIXTURE = ROOT / "corpus/acl2/x86-linear-address-inputs/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/LinearAddressInputs/Source.lean"
PIN = "07ad5beb3f4d8a8c7538086fd09edff52fbadf802f2a822531f3f7f7a3114b64"
PARENTS = (("X86ISA", "IA32E-LA-TO-PA"), ("X86ISA", "IA32E-LA-TO-PA-WITHOUT-TLB"))
MEMBER = ("ACL2", "MEMBER-EQUAL")
LAMBDA = sym("COMMON-LISP", "LAMBDA")
IF = sym("COMMON-LISP", "IF")
CORE = "ACL2:C3-TRANSLATION-CONTINUATION"


def check_prefix(scope, prefix):
    address, access, state = scope
    op, view, active, error = prefix
    same((op, view), (IF, call("NOT", call("X86ISA:APP-VIEW", state))), "application-view test")
    fail = call("CONS", quote(sym("COMMON-LISP", "T")), call("CONS", quote(0),
                call("CONS", state, quote(sym("COMMON-LISP", "NIL")))))
    same(error, fail, "application-view error triple")
    binder, *args = active
    same(binder[:2], [LAMBDA, [address, state, access]], "linear address binder")
    same(args, [call("ACL2:LOGEXT", quote(48), call("ACL2:LOGHEAD$INLINE", quote(48), address)), state, access],
         "signed linear address actuals")
    binder, *args = binder[2]
    same(binder[:2], [LAMBDA, [access, address, state]], "access binder")
    kinds = [sym("KEYWORD", name) for name in ("R", "W", "X")]
    same(args, [[IF, call("ACL2:MEMBER-EQUAL", access, quote(kinds)), access, quote(kinds[0])],
                address, state], "access kind and fallback")
    same(binder[2], call(CORE, address, access, state), "continuation arguments")


def project_parent(sig, raw):
    address, access, state = sig[2]
    binder, *args = raw
    same(binder[:2], [LAMBDA, [sym("ACL2", "__FUNCTION__"), access, address, state]], "wrapper binder")
    same(args, [quote(sig[0]), access, address, state], "wrapper actuals")
    op, view, active, fault = binder[2]
    addr_binder, *addr_args = active
    kind_binder, *kind_args = addr_binder[2]
    projected = [op, view,
                 [[*addr_binder[:2], [[*kind_binder[:2], call(CORE, address, access, state)], *kind_args]],
                  *addr_args],
                 fault]
    check_prefix(sig[2], projected)
    return projected


def body_hash(sig, raw):
    return sha256(json.dumps([sig[2], raw], separators=(",", ":")).encode()).hexdigest()


def check_declaration(nodes, identity, sig, digest):
    node = nodes[identity]
    same(signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                   node["stobj_function"]), identity, "declaration signature")
    same(digest, node["body_sha256"], f"{identity[1]} translated body")


def generate(document):
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    for identity, (sig, digest) in zip(PARENTS, document["parents"], strict=True):
        check_declaration(nodes, identity, sig, digest)
        check_prefix(sig[2], document["prefix"])
    member_sig, member = document["member"]
    check_declaration(nodes, MEMBER, member_sig, body_hash(member_sig, member))
    scope = document["parents"][0][0][2]

    def emit(name, variables, raw):
        return (f"def {name}Formals : List Name := {names(formals(variables))}\n"
                f"def {name} : Raw :=\n  {term(raw)}\n")

    declarations = [emit("translationPrefix", scope, document["prefix"]),
                    emit("member", member_sig[2], member)]
    for name, arity in (("observations", 4), ("memberCases", 3)):
        rows = document[name]
        same(bool(rows) and all(len(row) == arity for row in rows), True, f"{name} shape")
        cases = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        declarations.append(f"def {name} : List ({' × '.join(['Object'] * arity)}) := [\n{cases}]\n")
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned linear address inputs fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "linear address inputs fixture digest")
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
            (rows, member, prefix, observations, member_cases), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-linear-address-inputs", "linear-address-inputs.lisp")
            for sig, raw in rows:
                same(project_parent(sig, raw), prefix, "native projection")
            parents = [[sig, body_hash(sig, raw)] for sig, raw in rows]
            document = dict(book_sha256=book, closure_sha256=closure.PIN, parents=parents,
                            member=member, prefix=prefix, observations=observations, memberCases=member_cases)
            generate(document)
            fields = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                      for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(fields) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated linear address inputs")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
