#!/usr/bin/env python3
"""Compare declaration-only Lem scopes and an intact PPC types file with two sliced PPC imports."""

import argparse
import json
from pathlib import Path
import tempfile

from check import HERE, URL, fetch, run
from checkpoint import compiled_standard
from coverage import TARGETS, driver_environment, reference


def compiler(src, path, t, expected, missing=None):
    ref, _ = reference(src, path, t)
    if expected:
        if ref["phase"] == "checked" and ref["emitted"]:
            return ref["modules"]
    elif ref["phase"] == "type" and (missing is None or
                                     f"unbound variable for targets {{{t}}}: {missing}" in ref["message"]):
        return None
    raise ValueError(f"unexpected pinned {t} outcome for {path}: {ref}")


def probes(src, cases):
    files, tests = cases
    for name, body in files:
        (src / name).write_text(body, encoding="utf-8")
    for t in TARGETS:
        compiler(src, "b.lem", t, True)
        for path in ("B.N.f", "B.M.f"):
            (src / "c.lem").write_text(f"import B let use_f = {path}", encoding="utf-8")
            compiler(src, "c.lem", t, False, "f")
    for body, (_, expected) in tests:
        (src / "a.lem").write_text(body, encoding="utf-8")
        for t in TARGETS:
            compiler(src, "a.lem", t, expected)
    print(f"Checked a nested re-export, both rejected uses and {len(tests)} signature probes per target.")


def selected_imports(src):
    ppc = src / "examples/ppcmem-model"
    limited = src / "limited"
    limited.mkdir()
    for stem in ("bitwiseCompatibility", "machineDefTypes", "machineDefFreshIds"):
        name = stem + ".lem"
        (limited / name).write_bytes((ppc / name).read_bytes())
    for name, ranges in [
        ("machineDefUtils.lem", [(1, 1), (208, 211)]),
        ("machineDefValue.lem", [(1, 1), (33, 39), (52, 58), (79, 87), (170, 170)]),
    ]:
        lines = (ppc / name).read_bytes().splitlines(keepends=True)
        (limited / name).write_bytes(b"".join(line for lo, hi in ranges for line in lines[lo - 1:hi]))
    (limited / "client.lem").write_text(
        "open import MachineDefTypes\nlet use_cmp = compare_instruction_instance", encoding="utf-8")
    modules = []
    for t in TARGETS:
        modules.append(compiler(src, "limited/machineDefTypes.lem", t, True))
        compiler(src, "limited/client.lem", t, False, "compare_instruction_instance")
    if modules[0] != modules[1] or len(set(modules[0])) != 33:
        raise ValueError("different MachineDefTypes import closures")
    names = [m[0].lower() + m[1:] + ".lem" for m in modules[0]]
    paths = [f"limited/{n}" if (limited / n).exists() else f"library/{n}" for n in names]
    if len(paths) != 33 or sum(n.startswith("library/") for n in paths) != 28:
        raise ValueError("expected 28 intact library imports and five PPC modules")
    return paths


def check(work, remote, native):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms",
        "+Silmaril.Logic.Lem.Shallow.Batch", "+Silmaril.Logic.Lem.Shallow.Replay")
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    probes(src, json.loads(run(*lean, "--run", HERE / "examples/Signatures.lean")))
    paths = selected_imports(src)
    compiled = compiled_standard(work) if native else []
    print(run(*lean, *compiled, "--run", HERE / "examples/SignatureImports.lean", src, *paths,
              env=driver_environment(work, coverage=True), text=True), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    parser.add_argument("--native", action="store_true", help="load the compiled Standard checker (Linux)")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(args.repository.resolve()) if args.repository else URL, args.native)
