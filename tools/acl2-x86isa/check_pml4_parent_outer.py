#!/usr/bin/env python3
"""Pin the PML4 parent's outer lambda and APP-VIEW split around its generated frames."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_pml4_parent as parent
import check_pml4_walk as walk
from check_status_accessors import same
from check_step import term

OUTPUT = parent.DIRECTORY / "OuterSource.lean"
LAMBDA = ["symbol", "COMMON-LISP", "LAMBDA"]
IF = ["symbol", "COMMON-LISP", "IF"]


def rebuild(frames, remainder):
    """Reapply the generated lambda frames, innermost last, around the remainder."""
    raw = remainder
    for _label, _scope, parameters, actuals in reversed(frames):
        raw = [[LAMBDA, parameters, raw], *actuals]
    return raw


def walking_text(labels):
    text = "Source.remainder"
    for depth, label in reversed(list(enumerate(labels))):
        indent = "  " * (depth + 1)
        text = f".lambda Source.{label}Formals\n{indent}  ({text})\n{indent}  Source.{label}Actuals"
    return text


def generate(document):
    source, _frames_text = parent.generate(document)
    same(source, (parent.DIRECTORY / "Source.lean").read_text(encoding="utf-8"), "generated Source.lean")
    sig, body = document["parent"]
    frames, remainder = parent.collect(sig, body)
    (operator, parameters, split), *actuals = body
    same(operator, LAMBDA, "PML4 outer lambda")
    same((parameters, actuals), (frames[0][2], frames[0][3]), "PML4 outer frame")
    if len(split) != 4:
        raise ValueError("unexpected PML4 view split arity")
    head, test, walking, other = split
    same(head, IF, "PML4 view split")
    same(walking, rebuild(frames[1:], remainder), "PML4 walking arm")
    same(body, [[LAMBDA, parameters, [IF, test, rebuild(frames[1:], remainder), other]], *actuals],
         "PML4 parent body")
    labels = [label for label, *_ in frames[1:]]
    return "\n".join([
        "-- Generated from the pinned complete ACL2 8.7 PML4 parent.",
        "module", "", "public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source", "",
        "@[expose] public section", "",
        "namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.OuterSource", "",
        "open Translated", "",
        "/-- The APP-VIEW split's test. -/",
        f"def appViewTest : Raw := {term(test)}", "",
        "/-- The APP-VIEW split's return arm. -/",
        f"def appViewReturn : Raw := {term(other)}", "",
        "/-- The walking arm: the generated lambda frames around the generated remainder. -/",
        f"def walking : Raw := {walking_text(labels)}", "",
        "/-- The complete pinned parent body. -/",
        "def body : Raw := .lambda Source.outerFormals (.ite appViewTest walking appViewReturn) Source.outerActuals",
        "", "end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.OuterSource", ""])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        text = generate(walk.read_pinned(walk.FIXTURE.read_bytes()))
        if args.write:
            OUTPUT.write_text(text, encoding="utf-8")
        else:
            same(text, OUTPUT.read_text(encoding="utf-8"), f"generated {OUTPUT.name}")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
