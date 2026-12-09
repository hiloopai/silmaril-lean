#!/usr/bin/env python3
"""Bind ACL2 8.7's guards and guard obligations for tiny synthetic definitions to Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools/acl2-x86isa"))
from check_step import names, term
from check_x86_run import formals, symbol
from export_x86_run import TREE
from inventory import COMMIT

FIXTURE = ROOT / "corpus/acl2/guard-samples/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/Translated/Guards/Upstream/Source.lean"
PIN = "42ab2649998d68253737b2d1455c86f6a1e38146b32ceb7e6d04e1843ee19a32"
SOURCES = {"books/std/util/bstar.lisp": "dde9a791ea1ac5a80add5a36fc1590d0500bbd46ada2091f0d9bb7c57d2c1eef",
           "axioms.lisp": "50247ed0609257bcf08c4c6d365ccf1695bd2cbd2dfedff0f7bc516f9ce828b1"}
DEFINITIONS = {"SILMARIL-GUARD-ADD": "add", "SILMARIL-GUARD-COND": "cond", "SILMARIL-GUARD-LET": "bound",
               "SILMARIL-GUARD-LIST": "list", "SILMARIL-GUARD-BAD": "bad"}
CALLEES = {("ACL2", "BINARY-+"): "binaryAdd", ("COMMON-LISP", "CONS"): "cons",
           ("COMMON-LISP", "EQUAL"): "equal", ("ACL2", "ACL2-NUMBERP"): "numberp",
           ("COMMON-LISP", "CONSP"): "consp", ("COMMON-LISP", "CAR"): "car", ("COMMON-LISP", "NOT"): "not"}
CLASSES = {("KEYWORD", "COMMON-LISP-COMPLIANT"): "true", ("KEYWORD", "IDEAL"): "false"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def raw(node):
    return f"({term(node, '    ')})"


def raws(nodes):
    return "[" + ", ".join(map(raw, nodes)) + "]"


def generate(document):
    require(document["acl2_commit"] == COMMIT and document["acl2_tree"] == TREE, "unexpected ACL2 revision")
    require(document["source_sha256"] == SOURCES, "unexpected ACL2 source hashes")
    definitions, callees = document["definitions"], document["observations"]
    require([symbol(row[0]) for row in definitions] == [("ACL2", n) for n in DEFINITIONS], "definitions")
    require([symbol(row[0]) for row in callees] == list(CALLEES), "callee guards")
    lines = ["-- Generated from ACL2 8.7's guards for tests/logic/acl2/guard-samples.lsp.",
             "module", "", "public import Silmaril.Logic.ACL2.Translated.Defs", "",
             "@[expose] public section", "",
             "namespace Silmaril.Logic.ACL2.Translated.Guards.Upstream.Source", "",
             "open Translated", ""]
    for fn, parameters, guard, body, status, clauses in definitions:
        label = DEFINITIONS[symbol(fn)[1]]
        require(symbol(status) in CLASSES, f"unexpected symbol class for {label}")
        clauses = [] if clauses == ["symbol", "COMMON-LISP", "NIL"] else clauses
        lines += [f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}",
                  f"def {label}Body : Raw := {term(body)}",
                  f"/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/",
                  f"def {label}Compliant : Bool := {CLASSES[symbol(status)]}",
                  f"/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/",
                  f"def {label}Clauses : List (List Raw) := [" +
                  ", ".join(raws(clause) for clause in clauses) + "]", ""]
    for fn, parameters, guard in callees:
        label = CALLEES[symbol(fn)]
        lines += [f"def {label}GuardFormals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}", ""]
    lines += ["end Silmaril.Logic.ACL2.Translated.Guards.Upstream.Source", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        data = FIXTURE.read_bytes()
        require(sha256(data).hexdigest() == PIN, "the guard export differs from the pinned fixture")
        text = generate(json.loads(data))
        if args.write:
            SOURCE.parent.mkdir(parents=True, exist_ok=True)
            SOURCE.write_text(text, encoding="utf-8")
        else:
            require(SOURCE.read_text(encoding="utf-8") == text, "generated Source.lean differs")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
