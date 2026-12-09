#!/usr/bin/env python3
"""Bind ACL2 8.7's mbe bodies, guards and guard obligations for tiny synthetic definitions to Lean."""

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

FIXTURE = ROOT / "corpus/acl2/mbe-samples/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/Translated/Mbe/Upstream/Source.lean"
PIN = "3945e64d25507a255909345d1bbbd0c662f2436953d363b00e598e8ad3e487e3"
SOURCES = {"books/std/util/bstar.lisp": "dde9a791ea1ac5a80add5a36fc1590d0500bbd46ada2091f0d9bb7c57d2c1eef",
           "axioms.lisp": "50247ed0609257bcf08c4c6d365ccf1695bd2cbd2dfedff0f7bc516f9ce828b1"}
DEFINITIONS = {"SILMARIL-MBE-CAR": "mbeCar", "SILMARIL-MBE-FIX": "mbeFix", "SILMARIL-MBE-LOGIC": "mbeLogic",
               "SILMARIL-MBE-BAD": "mbeBad"}
CALLEES = {("ACL2", "RETURN-LAST"): "returnLast", ("COMMON-LISP", "CAR"): "car",
           ("COMMON-LISP", "CONSP"): "consp", ("COMMON-LISP", "EQUAL"): "equal",
           ("COMMON-LISP", "INTEGERP"): "integerp", ("ACL2", "IFIX"): "ifix",
           ("ACL2", "ACL2-NUMBERP"): "numberp", ("ACL2", "BINARY-+"): "binaryAdd", ("COMMON-LISP", "NOT"): "not"}
BODIES = {("ACL2", "RETURN-LAST"): "returnLast", ("ACL2", "IFIX"): "ifix"}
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
    definitions, (callees, bodies) = document["definitions"], document["observations"]
    require([symbol(row[0]) for row in definitions] == [("ACL2", n) for n in DEFINITIONS], "definitions")
    require([symbol(row[0]) for row in callees] == list(CALLEES), "callee guards")
    lines = ["-- Generated from ACL2 8.7's mbe export for tests/logic/acl2/mbe-samples.lsp.",
             "module", "", "public import Silmaril.Logic.ACL2.Translated.Defs", "",
             "@[expose] public section", "",
             "namespace Silmaril.Logic.ACL2.Translated.Mbe.Upstream.Source", "",
             "open Translated", ""]
    for fn, parameters, guard, body, logic, status, clauses in definitions:
        label = DEFINITIONS[symbol(fn)[1]]
        require(symbol(status) in CLASSES, f"unexpected symbol class for {label}")
        clauses = [] if clauses == ["symbol", "COMMON-LISP", "NIL"] else clauses
        lines += [f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}",
                  f"def {label}Body : Raw := {term(body)}",
                  f"/-- ACL2's `remove-guard-holders` of the body: the `:logic` code. -/",
                  f"def {label}Logic : Raw := {term(logic)}",
                  f"/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/",
                  f"def {label}Compliant : Bool := {CLASSES[symbol(status)]}",
                  f"/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/",
                  f"def {label}Clauses : List (List Raw) := [" +
                  ", ".join(raws(clause) for clause in clauses) + "]", ""]
    for fn, parameters, guard in callees:
        label = CALLEES[symbol(fn)]
        lines += [f"def {label}GuardFormals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}", ""]
    require([symbol(row[0]) for row in bodies] == list(BODIES), "callee definitions")
    for fn, parameters, body in bodies:
        label = BODIES[symbol(fn)]
        lines += [f"def {label}DefinitionFormals : List Name := {names(formals(parameters))}",
                  f"def {label}Definition : Raw := {term(body)}", ""]
    lines += ["end Silmaril.Logic.ACL2.Translated.Mbe.Upstream.Source", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        data = FIXTURE.read_bytes()
        require(sha256(data).hexdigest() == PIN, "the mbe export differs from the pinned fixture")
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
