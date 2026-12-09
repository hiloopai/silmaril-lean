#!/usr/bin/env python3
"""Pin the complete PML4 parent and generate its source lambda frames."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_pml4_walk as walk
from check_cache_lookup import lambda_application
from check_status_accessors import same
from check_step import names, term
from check_x86_run import formals

ROOT = walk.ROOT
DIRECTORY = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/Pml4Parent"
FRAME_NAMES = [
    "outer", "linear", "base", "address", "entry",
    "permissionUser", "permissionWrite", "permissionExecute", "marking", "mv", "fault",
]


def collect(sig, body):
    frames = []
    scope, raw = sig[2], body
    for index, label in enumerate(FRAME_NAMES):
        if index == 1:
            if raw[0] != ["symbol", "COMMON-LISP", "IF"]:
                raise ValueError("expected PML4 view split")
            raw = raw[2]
        ((_, parameters, next_body), *actuals) = raw
        lambda_application(raw)
        frames.append((label, scope, parameters, actuals))
        scope, raw = parameters, next_body
    return frames, raw


def generate(document):
    walk.generate(document)
    sig, body = document["parent"]
    frames, remainder = collect(sig, body)
    source = ["-- Generated from the pinned complete ACL2 8.7 PML4 parent.",
              "module", "", "public import Silmaril.Logic.ACL2.Translated.Defs", "",
              "@[expose] public section", "",
              "namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source", "",
              "open Translated", ""]
    checked = ["module", "", "public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Structural",
               "public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Check",
               "public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source", "",
               "@[expose] public section", "",
               "namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent", "",
               "open Standard Object Translated", ""]
    for label, scope, parameters, actuals in frames:
        source.extend([
            f"def {label}Scope : List Name := {names(formals(scope))}",
            f"def {label}Formals : List Name := {names(formals(parameters))}",
            f"def {label}Actuals : RawArgs := RawArgs.ofList [",
            "  " + ",\n  ".join(term(actual) for actual in actuals) + "]", ""])
        checked.extend([
            f"def {label} (calls : Pml4Walk.Calls) : Frame (Pml4Parent.signature calls)",
            f"    Source.{label}Scope Source.{label}Formals :=",
            f"  Frame.ofRaw _ _ _ Source.{label}Actuals (by decide) (by rfl) (by rfl)", ""])
    source.extend([
        f"def remainderScope : List Name := {names(formals(frames[-1][2]))}",
        f"def remainder : Raw := {term(remainder)}", "",
        "end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source", ""])
    checked.extend(["end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent", ""])
    return "\n".join(source), "\n".join(checked)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    try:
        doc = walk.read_pinned(walk.FIXTURE.read_bytes())
        src, thms = generate(doc)
        for path, text in [(DIRECTORY / "Source.lean", src), (DIRECTORY / "Frames.lean", thms)]:
            if parser.parse_args().write:
                path.write_text(text, encoding="utf-8")
            else:
                same(text, path.read_text(encoding="utf-8"), f"generated {path.name}")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
