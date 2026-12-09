#!/usr/bin/env python3
"""Bind ACL2 8.7's MV-LET caller of the multiple-value SIL-TOY function SIL-TOY-PEEK-BUMP to Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(ROOT / "tools/acl2-x86isa"))
import check_stobj_mv as mv
import check_toy_defstobj as toy
from check_step import names, term
from check_x86_run import formals, is_symbol, symbol
from export_x86_run import TREE
from inventory import COMMIT

FIXTURE = ROOT / "corpus/acl2/stobj-mvlet-samples/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/Translated/StobjFlow/MvLet/Upstream/Source.lean"
PIN = "33b26461d3b826f5f254777548e5f8ac5fbed8e47afdb163b9af4c920977dfb6"
STOBJ_FUNCTIONS = ("TOY-SCALAR", "UPDATE-TOY-SCALAR", "SIL-TOYP")
DEFINITIONS = {"SIL-TOY-PEEK-BUMP": "peekBump", "SIL-TOY-PEEK-RESTORE": "peekRestore"}
ATTEMPTS = {"SIL-TOY-KEEP": "keep", "SIL-TOY-DROP": "drop", "SIL-TOY-WHOLE": "whole"}
CALLEES = {("ACL2", "BINARY-+"): "binaryAdd", ("COMMON-LISP", "INTEGERP"): "integerp", ("ACL2", "MV-NTH"): "mvNth"}
CLASSES = mv.CLASSES
LET, MV_LET, QUOTE, DEFUN, DECLARE = (("COMMON-LISP", "LET"), ("ACL2", "MV-LET"), ("COMMON-LISP", "QUOTE"),
                                      ("COMMON-LISP", "DEFUN"), ("COMMON-LISP", "DECLARE"))
LAMBDA = ["symbol", "COMMON-LISP", "LAMBDA"]
MV_VAR = ["symbol", "ACL2", "MV"]
MV_NTH = ["symbol", "ACL2", "MV-NTH"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def free_variables(node):
    if is_symbol(node):
        return {symbol(node)}
    if symbol(node[0]) == QUOTE:
        return set()
    return set().union(*map(free_variables, node[1:])) if node[1:] else set()


def mv_let(variables, value, body):
    """ACL2's translation of a closed MV-LET: bind MV to the value, then each variable to its MV-NTH."""
    projections = [[MV_NTH, [["symbol", "COMMON-LISP", "QUOTE"], i], MV_VAR] for i in range(len(variables))]
    return [[LAMBDA, [MV_VAR], [[LAMBDA, variables, body], *projections]], value]


def translate(node):
    """Translate the rejected sources: a one-binding LET, or an MV-LET, each with a closed body."""
    if is_symbol(node) or symbol(node[0]) == QUOTE:
        return node
    if symbol(node[0]) == LET:
        require(len(node) == 3, "LET with declarations")
        ((variable, value),), body = node[1], node[2]
        require(free_variables(body) <= {symbol(variable)}, "LET body has other free variables")
        return [[LAMBDA, [variable], translate(body)], translate(value)]
    if symbol(node[0]) == MV_LET:
        require(len(node) == 4, "MV-LET with declarations")
        variables, value, body = node[1], node[2], node[3]
        require(free_variables(body) <= set(map(symbol, variables)), "MV-LET body has other free variables")
        return mv_let(variables, translate(value), translate(body))
    return [node[0], *map(translate, node[1:])]


def check_caller_shape(body):
    """The admitted caller's translation is exactly what `mv_let` renders for the rejected events."""
    (_, (tuple_var,), ((_, variables, inner), *projections)), value = body
    require(tuple_var == MV_VAR, "MV-LET tuple variable")
    require(mv_let(variables, value, inner) == body, "the caller is not the closed MV-LET shape")


def generate(document):
    require(document["acl2_commit"] == COMMIT and document["acl2_tree"] == TREE, "unexpected ACL2 revision")
    require(document["source_sha256"] == mv.SOURCES, "unexpected ACL2 source hashes")
    toy_data = toy.FIXTURE.read_bytes()
    require(sha256(toy_data).hexdigest() == toy.PIN, "the toy DEFSTOBJ export differs from its pin")
    toy_rows = {symbol(row[0]): row for row in json.loads(toy_data)["definitions"]}
    mv_data = mv.FIXTURE.read_bytes()
    require(sha256(mv_data).hexdigest() == mv.PIN, "the stobj MV export differs from its pin")
    mv_rows = {symbol(row[0]): row for row in json.loads(mv_data)["definitions"]}
    rows = document["definitions"]
    expected = [("ACL2", n) for n in [*STOBJ_FUNCTIONS, *DEFINITIONS]]
    require([symbol(row[0]) for row in rows] == expected, "exported definitions")
    lines = ["-- Generated from ACL2 8.7's export of tests/logic/acl2/stobj-mvlet-samples.lsp.",
             "module", "", "public import Silmaril.Logic.ACL2.Translated.Defs", "",
             "@[expose] public section", "",
             "namespace Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Upstream.Source", "",
             "open Translated", ""]
    for row in rows:
        fn, parameters, inputs, outputs, guard, body, status = row
        key = symbol(fn)
        if key[1] in STOBJ_FUNCTIONS:
            # The same generated DEFSTOBJ functions as the existing pinned toy export.
            other = toy_rows[key]
            require([other[2], other[3], other[4], other[5]] == [parameters, inputs, outputs, body],
                    f"{key[1]} differs from the toy DEFSTOBJ export")
            continue
        label = DEFINITIONS[key[1]]
        if label == "peekBump":
            # The callee is the already-checked definition of the pinned stobj MV export.
            require(mv_rows[key] == row, "SIL-TOY-PEEK-BUMP differs from the stobj MV export")
        else:
            check_caller_shape(body)
        lines += [f"def {label}Body : Raw := {term(body)}",
                  f"def {label}Compliant : Bool := {CLASSES[symbol(status)]}",
                  f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}StobjsIn : List (Option Name) := {mv.optional_names(inputs)}",
                  f"def {label}StobjsOut : List (Option Name) := {mv.optional_names(outputs)}",
                  f"def {label}Guard : Raw := {term(guard)}", ""]
    attempts, admitted, callees = document["observations"]
    require(len(attempts) == len(ATTEMPTS) == len(admitted), "rejected events")
    for attempt, defined in zip(attempts, admitted, strict=True):
        head, fn, parameters, declaration, body = attempt
        require(symbol(head) == DEFUN and symbol(declaration[0]) == DECLARE, "expected a DEFUN event")
        label = ATTEMPTS[symbol(fn)[1]]
        lines += ["/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates its",
                  "closed LET or MV-LET as ACL2 translated the admitted caller; every other form is already",
                  "translated syntax. -/",
                  f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"def {label}Body : Raw := {term(translate(body))}",
                  f"def {label}Admitted : Bool := {'false' if defined == mv.NIL else 'true'}", ""]
    require([symbol(row[0]) for row in callees] == list(CALLEES), "callee guards")
    for fn, parameters, guard in callees:
        label = CALLEES[symbol(fn)]
        lines += [f"def {label}GuardFormals : List Name := {names(formals(parameters))}",
                  f"def {label}Guard : Raw := {term(guard)}", ""]
    lines += ["end Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Upstream.Source", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        data = FIXTURE.read_bytes()
        require(sha256(data).hexdigest() == PIN, "the stobj MV-LET export differs from the pinned fixture")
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
