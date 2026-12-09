#!/usr/bin/env python3
"""Bind ACL2 8.7's translation of tiny b* definitions to Lean, with their source b* forms."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools/acl2-x86isa"))
from check_status_accessors import object_term
from check_step import names, term
from check_x86_run import QUOTE, formals, is_symbol, symbol
from export_x86_run import TREE
from inventory import COMMIT

FIXTURE = ROOT / "corpus/acl2/bstar-samples/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/Translated/BStar/Upstream/Source.lean"
PIN = "1d2b57739dd8491da4c5733f09ec35ebddd49be7fdee44111868fa252a09e0c0"
SOURCES = {"books/std/util/bstar.lisp": "dde9a791ea1ac5a80add5a36fc1590d0500bbd46ada2091f0d9bb7c57d2c1eef",
           "axioms.lisp": "50247ed0609257bcf08c4c6d365ccf1695bd2cbd2dfedff0f7bc516f9ce828b1"}
DEFINITIONS = {("ACL2", "SILMARIL-BSTAR-BIND"): "bind", ("ACL2", "SILMARIL-BSTAR-WHEN"): "whenReturn",
               ("ACL2", "SILMARIL-BSTAR-SHADOW"): "shadow"}
DEFUN, BSTAR, WHEN = ("COMMON-LISP", "DEFUN"), ("ACL2", "B*"), ("COMMON-LISP", "WHEN")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def subterms(node):
    yield node
    if isinstance(node, list) and node and not is_symbol(node) and not (
            is_symbol(node[0]) and symbol(node[0]) == QUOTE):
        for child in node:
            yield from subterms(child)


def leaf(node, body):
    """A source leaf is accepted only if ACL2's translated body contains it verbatim."""
    require(any(node == sub for sub in subterms(body)), f"source leaf {node!r} is not in the translation")
    return f"({term(node, '    ')})"


def form(event, body):
    require(len(event) == 4 and symbol(event[0]) == DEFUN, "expected a DEFUN event")
    macro = event[3]
    require(isinstance(macro, list) and len(macro) == 3 and symbol(macro[0]) == BSTAR,
            "expected a single b* body")
    binders = []
    for binder in macro[1]:
        require(isinstance(binder, list) and len(binder) == 2, "expected a two-element b* binder")
        pattern, value = binder
        if is_symbol(pattern):
            binders.append(f".bind {names([symbol(pattern)])[1:-1]} {leaf(value, body)}")
        else:
            require(isinstance(pattern, list) and len(pattern) == 2 and symbol(pattern[0]) == WHEN,
                    "only simple and (when test) binders are in the fragment")
            binders.append(f".when {leaf(pattern[1], body)} {leaf(value, body)}")
    return "⟨[\n    " + ",\n    ".join(binders) + "],\n  " + leaf(macro[2], body) + "⟩"


def generate(document):
    require(document["acl2_commit"] == COMMIT and document["acl2_tree"] == TREE, "unexpected ACL2 revision")
    require(document["source_sha256"] == SOURCES, "unexpected ACL2 source hashes")
    rows = document["definitions"]
    require([symbol(row[0]) for row in rows] == list(DEFINITIONS), "unexpected exported definitions")
    lines = ["-- Generated from ACL2 8.7's translation of tests/logic/acl2/bstar-samples.lsp.",
             "module", "", "public import Silmaril.Logic.ACL2.Translated.BStar.Defs", "",
             "@[expose] public section", "",
             "namespace Silmaril.Logic.ACL2.Translated.BStar.Upstream.Source", "",
             "open Translated Standard", ""]
    for fn, arity, parameters, event, body in rows:
        label = DEFINITIONS[symbol(fn)]
        require(arity == len(formals(parameters)) and event[2] == parameters, f"formals of {label}")
        lines += [f"def {label}Formals : List Name := {names(formals(parameters))}",
                  f"/-- ACL2's translated body. -/",
                  f"def {label}Body : Raw := {term(body)}",
                  f"/-- The submitted b* form, with leaves found verbatim in the translated body. -/",
                  f"def {label}Form : BStar.Form := {form(event, body)}", ""]
    observations = []
    for fn, args, result in document["observations"]:
        label = DEFINITIONS[symbol(fn)]
        observations.append(f"  ({json.dumps(label)}, [{', '.join(map(object_term, args))}], "
                            f"{object_term(result)})")
    lines += ["/-- ACL2's own evaluation of the admitted definitions. -/",
              "def observations : List (String × List Object × Object) := [",
              ",\n".join(observations) + "]", "",
              "end Silmaril.Logic.ACL2.Translated.BStar.Upstream.Source", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        data = FIXTURE.read_bytes()
        require(sha256(data).hexdigest() == PIN, "the b* export differs from the pinned fixture")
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
