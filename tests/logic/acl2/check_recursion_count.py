#!/usr/bin/env python3
"""Bind ACL2 8.7's recursive list count (SIL-COUNT) and its two rejected definitions to Lean."""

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

FIXTURE = ROOT / "corpus/acl2/recursion-count-samples/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/Translated/RecursiveArith/Upstream/Source.lean"
PIN = "fc7dc69dff55017c2e24dfed8dd298fc8aef9b675800b153c3c681847df0d266"
SOURCES = {"books/std/util/bstar.lisp": "dde9a791ea1ac5a80add5a36fc1590d0500bbd46ada2091f0d9bb7c57d2c1eef",
           "axioms.lisp": "50247ed0609257bcf08c4c6d365ccf1695bd2cbd2dfedff0f7bc516f9ce828b1"}
ATTEMPTS = {"SIL-COUNT-STUCK": "stuck", "SIL-COUNT-NESTED": "nested"}
CALLEES = {("COMMON-LISP", "ENDP"): "endp", ("COMMON-LISP", "CDR"): "cdr", ("ACL2", "TRUE-LISTP"): "trueListp",
           ("ACL2", "BINARY-+"): "binaryAdd", ("ACL2", "ACL2-NUMBERP"): "numberp"}
CLASSES = {("KEYWORD", "COMMON-LISP-COMPLIANT"): "true", ("KEYWORD", "IDEAL"): "false"}
NIL = ["symbol", "COMMON-LISP", "NIL"]
QUOTE = ["symbol", "COMMON-LISP", "QUOTE"]
PLUS, BINARY_PLUS = ("COMMON-LISP", "+"), ["symbol", "ACL2", "BINARY-+"]
DEFUN, DECLARE = ("COMMON-LISP", "DEFUN"), ("COMMON-LISP", "DECLARE")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def translate(node):
    """Translate the rejected sources: integers are quoted and a binary `+` is BINARY-+."""
    if isinstance(node, int) and not isinstance(node, bool):
        return [QUOTE, node]
    if is_symbol(node) or node[0] == QUOTE:
        return node
    if symbol(node[0]) == PLUS:
        require(len(node) == 3, "only binary + is translated")
        return [BINARY_PLUS, translate(node[1]), translate(node[2])]
    return [node[0], *map(translate, node[1:])]


def clauses(items):
    return ("[" + ",\n    ".join("[" + ", ".join(term(literal) for literal in clause) + "]"
                                for clause in items) + "]")


def generate(document):
    require(document["acl2_commit"] == COMMIT and document["acl2_tree"] == TREE, "unexpected ACL2 revision")
    require(document["source_sha256"] == SOURCES, "unexpected ACL2 source hashes")
    [[fn, parameters, measure, guard, body, status, obligations]] = document["definitions"]
    require(symbol(fn) == ("ACL2", "SIL-COUNT"), "exported definition")
    lines = ["-- Generated from ACL2 8.7's export of tests/logic/acl2/recursion-count-samples.lsp.",
             "module", "", "public import Silmaril.Logic.ACL2.Translated.Defs", "",
             "@[expose] public section", "",
             "namespace Silmaril.Logic.ACL2.Translated.RecursiveArith.Upstream.Source", "",
             "open Translated", "",
             f"def countFormals : List Name := {names(formals(parameters))}",
             f"def countMeasure : Raw := {term(measure)}",
             f"def countGuard : Raw := {term(guard)}",
             f"def countBody : Raw := {term(body)}",
             f"def countCompliant : Bool := {CLASSES[symbol(status)]}",
             "/-- ACL2's guard conjecture after :limited simplification: each clause is a disjunction. -/",
             f"def countObligations : List (List Raw) := {clauses(obligations)}", ""]
    attempts, admitted, callees = document["observations"]
    require(len(attempts) == len(ATTEMPTS) == len(admitted), "rejected definitions")
    for attempt, defined in zip(attempts, admitted, strict=True):
        head, name, parameters, declaration, source = attempt
        require(symbol(head) == DEFUN and symbol(declaration[0]) == DECLARE, "expected a DEFUN event")
        label = ATTEMPTS[symbol(name)[1]]
        lines += ["/-- ACL2 rejected this definition, so it has no ACL2 translation. The generator quotes its",
                  "integers and writes its binary `+` as BINARY-+; every other form is already translated. -/",
                  f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}Body : Raw := {term(translate(source))}",
                  f"def {label}Admitted : Bool := {'false' if defined == NIL else 'true'}", ""]
    require([symbol(row[0]) for row in callees] == list(CALLEES), "callee guards")
    for name, parameters, guard, callee_body in callees:
        label = CALLEES[symbol(name)]
        lines += [f"def {label}GuardFormals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}"]
        if callee_body != NIL:
            lines += [f"def {label}Body : Raw := {term(callee_body)}"]
        lines += [""]
    lines += ["end Silmaril.Logic.ACL2.Translated.RecursiveArith.Upstream.Source", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        data = FIXTURE.read_bytes()
        require(sha256(data).hexdigest() == PIN, "the recursion count export differs from the pinned fixture")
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
