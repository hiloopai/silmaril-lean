#!/usr/bin/env python3
"""Bind ACL2 8.7's stobj multiple-value samples over the existing SIL-TOY stobj to Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(ROOT / "tools/acl2-x86isa"))
import check_toy_defstobj as toy
from check_step import name, names, term
from check_x86_run import formals, is_symbol, symbol
from export_x86_run import TREE
from inventory import COMMIT

FIXTURE = ROOT / "corpus/acl2/stobj-mv-samples/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/Translated/StobjFlow/Mv/Upstream/Source.lean"
PIN = "63e275e5efd0d22a8224779efea733906a859245ca0928dcdc85b3c30c2a2395"
SOURCES = {"books/std/util/bstar.lisp": "dde9a791ea1ac5a80add5a36fc1590d0500bbd46ada2091f0d9bb7c57d2c1eef",
           "axioms.lisp": "50247ed0609257bcf08c4c6d365ccf1695bd2cbd2dfedff0f7bc516f9ce828b1"}
STOBJ_FUNCTIONS = {"TOY-SCALAR": "toyScalar", "UPDATE-TOY-SCALAR": "updateToyScalar", "SIL-TOYP": "silToyp"}
DEFINITIONS = {"SIL-TOY-PEEK-BUMP": "peekBump", "SIL-TOY-RESET": "reset"}
ATTEMPTS = {"SIL-TOY-TWICE": "twice", "SIL-TOY-MIXED": "mixed", "SIL-TOY-LISTED": "listed"}
CALLEES = {("ACL2", "BINARY-+"): "binaryAdd", ("COMMON-LISP", "INTEGERP"): "integerp",
           ("COMMON-LISP", "CONS"): "cons", ("COMMON-LISP", "EQUAL"): "equal"}
CLASSES = {("KEYWORD", "COMMON-LISP-COMPLIANT"): "true", ("KEYWORD", "IDEAL"): "false"}
NIL = ["symbol", "COMMON-LISP", "NIL"]
QUOTE, DEFUN, DECLARE, MV = (("COMMON-LISP", "QUOTE"), ("COMMON-LISP", "DEFUN"),
                             ("COMMON-LISP", "DECLARE"), ("ACL2", "MV"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def translate(node):
    """Translate the rejected sources, whose only macro is MV: ACL2's proper CONS list of its values."""
    if is_symbol(node) or symbol(node[0]) == QUOTE:
        return node
    if symbol(node[0]) == MV:
        result = [["symbol", "COMMON-LISP", "QUOTE"], NIL]
        for value in reversed(node[1:]):
            result = [["symbol", "COMMON-LISP", "CONS"], translate(value), result]
        return result
    return [node[0], *map(translate, node[1:])]


def optional_names(items):
    return "[" + ", ".join("none" if item == NIL else f"some {name(symbol(item))}" for item in items) + "]"


def generate(document):
    require(document["acl2_commit"] == COMMIT and document["acl2_tree"] == TREE, "unexpected ACL2 revision")
    require(document["source_sha256"] == SOURCES, "unexpected ACL2 source hashes")
    toy_data = toy.FIXTURE.read_bytes()
    require(sha256(toy_data).hexdigest() == toy.PIN, "the toy DEFSTOBJ export differs from its pin")
    toy_rows = {symbol(row[0]): row for row in json.loads(toy_data)["definitions"]}
    rows = document["definitions"]
    expected = [("ACL2", n) for n in [*STOBJ_FUNCTIONS, *DEFINITIONS]]
    require([symbol(row[0]) for row in rows] == expected, "exported definitions")
    lines = ["-- Generated from ACL2 8.7's export of tests/logic/acl2/stobj-mv-samples.lsp.",
             "module", "", "public import Silmaril.Logic.ACL2.Translated.Defs", "",
             "@[expose] public section", "",
             "namespace Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream.Source", "",
             "open Translated", ""]
    for fn, parameters, inputs, outputs, guard, body, status in rows:
        key = symbol(fn)
        if key[1] in STOBJ_FUNCTIONS:
            require(len(outputs) == 1, f"{key[1]} returns multiple values")
            # The same generated DEFSTOBJ functions as the existing pinned toy export.
            row = toy_rows[key]
            require([row[2], row[3], row[4], row[5]] == [parameters, inputs, outputs, body],
                    f"{key[1]} differs from the toy DEFSTOBJ export")
            label = STOBJ_FUNCTIONS[key[1]]
        else:
            label = DEFINITIONS[key[1]]
            lines += [f"def {label}Body : Raw := {term(body)}",
                      f"def {label}Compliant : Bool := {CLASSES[symbol(status)]}"]
        lines += [f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}StobjsIn : List (Option Name) := {optional_names(inputs)}",
                  (f"def {label}StobjOut : Option Name := {optional_names(outputs)[1:-1]}"
                   if key[1] in STOBJ_FUNCTIONS else
                   f"def {label}StobjsOut : List (Option Name) := {optional_names(outputs)}"),
                  f"def {label}Guard : Raw := {term(guard)}", ""]
    attempts, admitted, callees = document["observations"]
    require(len(attempts) == len(ATTEMPTS) == len(admitted), "rejected events")
    for attempt, defined in zip(attempts, admitted, strict=True):
        head, fn, parameters, declaration, body = attempt
        require(symbol(head) == DEFUN and symbol(declaration[0]) == DECLARE, "expected a DEFUN event")
        label = ATTEMPTS[symbol(fn)[1]]
        lines += ["/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates",
                  "its MV forms to ACL2's CONS lists; every other form is already translated syntax. -/",
                  f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}Body : Raw := {term(translate(body))}",
                  f"def {label}Admitted : Bool := {'false' if defined == NIL else 'true'}", ""]
    require([symbol(row[0]) for row in callees] == list(CALLEES), "callee guards")
    for fn, parameters, guard in callees:
        label = CALLEES[symbol(fn)]
        lines += [f"def {label}GuardFormals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}", ""]
    lines += ["end Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream.Source", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        data = FIXTURE.read_bytes()
        require(sha256(data).hexdigest() == PIN, "the stobj MV export differs from the pinned fixture")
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
