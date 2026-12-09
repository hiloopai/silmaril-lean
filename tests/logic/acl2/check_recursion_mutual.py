#!/usr/bin/env python3
"""Bind ACL2 8.7's mutually recursive SIL-EVENS and SIL-ODDS and the rejected edited clique to Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(ROOT / "tools/acl2-x86isa"))
from check_step import names, term
from check_x86_run import formals, is_symbol, symbol
from export_x86_run import TREE
from inventory import COMMIT

FIXTURE = ROOT / "corpus/acl2/recursion-mutual-samples/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/Translated/RecursiveMutual/Upstream/Source.lean"
PIN = "129ac8b42b129bdfe4f52abd724f00137a0df9144fbe89e512b63415b765e00f"
SOURCES = {"books/std/util/bstar.lisp": "dde9a791ea1ac5a80add5a36fc1590d0500bbd46ada2091f0d9bb7c57d2c1eef",
           "axioms.lisp": "50247ed0609257bcf08c4c6d365ccf1695bd2cbd2dfedff0f7bc516f9ce828b1"}
DEFINITIONS = {"SIL-EVENS": "evens", "SIL-ODDS": "odds"}
ATTEMPTS = {"SIL-EVENS-STUCK": "evensStuck", "SIL-ODDS-STUCK": "oddsStuck"}
CALLEES = {("COMMON-LISP", "ENDP"): "endp", ("COMMON-LISP", "CAR"): "car", ("COMMON-LISP", "CDR"): "cdr",
           ("ACL2", "TRUE-LISTP"): "trueListp", ("COMMON-LISP", "LISTP"): "listp"}
CLASSES = {("KEYWORD", "COMMON-LISP-COMPLIANT"): "true", ("KEYWORD", "IDEAL"): "false"}
NIL = ["symbol", "COMMON-LISP", "NIL"]
QUOTE = ["symbol", "COMMON-LISP", "QUOTE"]
MUTUAL, DEFUN, DECLARE = ("ACL2", "MUTUAL-RECURSION"), ("COMMON-LISP", "DEFUN"), ("COMMON-LISP", "DECLARE")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def translate(node):
    """Translate the rejected bodies: a bare NIL is the quoted symbol; every other form is translated."""
    if node == NIL:
        return [QUOTE, NIL]
    if is_symbol(node) or node[0] == QUOTE:
        return node
    return [node[0], *map(translate, node[1:])]


def clauses(items):
    return ("[" + ",\n    ".join("[" + ", ".join(term(literal) for literal in clause) + "]"
                                for clause in items) + "]")


def generate(document):
    require(document["acl2_commit"] == COMMIT and document["acl2_tree"] == TREE, "unexpected ACL2 revision")
    require(document["source_sha256"] == SOURCES, "unexpected ACL2 source hashes")
    rows = document["definitions"]
    require([symbol(row[0]) for row in rows] == [("ACL2", n) for n in DEFINITIONS], "exported definitions")
    lines = ["-- Generated from ACL2 8.7's export of tests/logic/acl2/recursion-mutual-samples.lsp.",
             "module", "", "public import Silmaril.Logic.ACL2.Translated.Defs", "",
             "@[expose] public section", "",
             "namespace Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Source", "",
             "open Translated", ""]
    for fn, parameters, measure, guard, body, status, obligations in rows:
        label = DEFINITIONS[symbol(fn)[1]]
        lines += [f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}Measure : Raw := {term(measure)}",
                  f"def {label}Guard : Raw := {term(guard)}",
                  f"def {label}Body : Raw := {term(body)}",
                  f"def {label}Compliant : Bool := {CLASSES[symbol(status)]}",
                  "/-- ACL2's guard conjecture after :limited simplification: each clause is a disjunction. -/",
                  f"def {label}Obligations : List (List Raw) := {clauses(obligations)}", ""]
    attempts, admitted, callees = document["observations"]
    require(len(attempts) == 1 and symbol(attempts[0][0]) == MUTUAL, "one rejected MUTUAL-RECURSION event")
    events = attempts[0][1:]
    require(len(events) == len(ATTEMPTS) == len(admitted), "rejected definitions")
    for event, defined in zip(events, admitted, strict=True):
        head, fn, parameters, declaration, body = event
        require(symbol(head) == DEFUN and symbol(declaration[0]) == DECLARE, "expected a DEFUN event")
        label = ATTEMPTS[symbol(fn)[1]]
        lines += ["/-- ACL2 rejected this clique, so it has no ACL2 translation. The generator quotes its bare",
                  "NIL; every other form is already translated syntax. -/",
                  f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}Body : Raw := {term(translate(body))}",
                  f"def {label}Admitted : Bool := {'false' if defined == NIL else 'true'}", ""]
    require([symbol(row[0]) for row in callees] == list(CALLEES), "callee guards")
    for name, parameters, guard, callee_body in callees:
        label = CALLEES[symbol(name)]
        lines += [f"def {label}GuardFormals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}"]
        if callee_body != NIL:
            lines += [f"def {label}Body : Raw := {term(callee_body)}"]
        lines += [""]
    lines += ["end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Source", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        data = FIXTURE.read_bytes()
        require(sha256(data).hexdigest() == PIN, "the mutual recursion export differs from the pinned fixture")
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
