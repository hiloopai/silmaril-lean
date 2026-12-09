#!/usr/bin/env python3
"""Bind ACL2 8.7's recursive guard samples (SIL-COPY and SIL-COPY-WEAK) to Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(ROOT / "tools/acl2-x86isa"))
from check_step import names, term
from check_x86_run import formals, symbol
from export_x86_run import TREE
from inventory import COMMIT

FIXTURE = ROOT / "corpus/acl2/recursion-guard-samples/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/Translated/RecursiveGuards/Upstream/Source.lean"
PIN = "51600f0b64aa655da0b4004727a5a34c486a65cf8f36b403b9a1481e48230819"
SOURCES = {"books/std/util/bstar.lisp": "dde9a791ea1ac5a80add5a36fc1590d0500bbd46ada2091f0d9bb7c57d2c1eef",
           "axioms.lisp": "50247ed0609257bcf08c4c6d365ccf1695bd2cbd2dfedff0f7bc516f9ce828b1"}
DEFINITIONS = {"SIL-COPY": "copy", "SIL-COPY-WEAK": "weak"}
CALLEES = {("COMMON-LISP", "ENDP"): "endp", ("COMMON-LISP", "CAR"): "car", ("COMMON-LISP", "CDR"): "cdr",
           ("ACL2", "TRUE-LISTP"): "trueListp", ("COMMON-LISP", "LISTP"): "listp"}
CLASSES = {("KEYWORD", "COMMON-LISP-COMPLIANT"): "true", ("KEYWORD", "IDEAL"): "false"}
NIL = ["symbol", "COMMON-LISP", "NIL"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def clauses(items):
    return ("[" + ",\n    ".join("[" + ", ".join(term(literal) for literal in clause) + "]"
                                for clause in items) + "]")


def generate(document):
    require(document["acl2_commit"] == COMMIT and document["acl2_tree"] == TREE, "unexpected ACL2 revision")
    require(document["source_sha256"] == SOURCES, "unexpected ACL2 source hashes")
    rows = document["definitions"]
    require([symbol(row[0]) for row in rows] == [("ACL2", n) for n in DEFINITIONS], "exported definitions")
    lines = ["-- Generated from ACL2 8.7's export of tests/logic/acl2/recursion-guard-samples.lsp.",
             "module", "", "public import Silmaril.Logic.ACL2.Translated.Defs", "",
             "@[expose] public section", "",
             "namespace Silmaril.Logic.ACL2.Translated.RecursiveGuards.Upstream.Source", "",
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
    attempts, classes, callees = document["observations"]
    require(len(attempts) == 1 and symbol(attempts[0][0]) == ("ACL2", "VERIFY-GUARDS")
            and symbol(attempts[0][1]) == ("ACL2", "SIL-COPY-WEAK"), "the guard verification attempt")
    require([symbol(c) for c in classes] == [("KEYWORD", "COMMON-LISP-COMPLIANT"), ("KEYWORD", "IDEAL")],
            "symbol classes after the attempt")
    lines += ["/-- ACL2 ran (verify-guards sil-copy-weak); afterwards SIL-COPY-WEAK is still :ideal. -/",
              f"def weakVerifiedAfterAttempt : Bool := {CLASSES[symbol(classes[1])]}", ""]
    require([symbol(row[0]) for row in callees] == list(CALLEES), "callee guards")
    for fn, parameters, guard, body in callees:
        label = CALLEES[symbol(fn)]
        lines += [f"def {label}GuardFormals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}"]
        if body != NIL:
            lines += [f"def {label}Body : Raw := {term(body)}"]
        lines += [""]
    lines += ["end Silmaril.Logic.ACL2.Translated.RecursiveGuards.Upstream.Source", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        data = FIXTURE.read_bytes()
        require(sha256(data).hexdigest() == PIN, "the recursion guard export differs from the pinned fixture")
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
