#!/usr/bin/env python3
"""Compare declaration-only Lem scopes and an intact PPC types file with two sliced PPC imports."""

import argparse
import json
import os
import subprocess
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


def images(src, work, paths, lean):
    """Compare the kernel slices. Add the original filter's module to the larger trial."""
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Elaboration.Resolve.Restriction.Thms",
        "+Silmaril.Logic.Lem.Pattern.Partial.Image", "+Silmaril.Logic.Lem.Shallow.Standard",
        "+Silmaril.Logic.Lem.Shallow.Targets")
    fixture = json.loads(run(*lean, "--run", HERE / "examples/PairImage.lean"))
    files = dict(fixture)
    if not len(fixture) == len(files) == 5:
        raise ValueError("expected exactly five kernel fixture files")
    name = "machineDefAxiomaticCore.lem"
    root = "limited/" + name
    (src / root).write_bytes((src / "examples/ppcmem-model" / name).read_bytes())
    cmm = "examples/cpp/cmm.lem"
    for file, prelude, indices in [
        (root, ["open import Set Bool"], [81, 82]),
        (cmm, ["open import Basic_classes"], [1756, 1757]),
        ("library/basic_classes.lem", [], [*range(22, 26), 86, 263, 264, 265, *range(328, 335), 350, 351, 352]),
        ("library/set.lem", ["open import Basic_classes"], [113, 119, 120]),
        ("library/bool.lem", [], range(35, 40)),
    ]:
        lines = (src / file).read_text(encoding="utf-8").splitlines()
        if files[Path(file).name] != "\n".join(prelude + [lines[i - 1] for i in indices]):
            raise ValueError(f"different kernel fixture in {file}")
    body = files["cmm.lem"].replace("open import Basic_classes", "open import Pervasives_extra")
    for stem, z in [("compose", "z"), ("cyclic", "if true then z else (z,z)"),
                    ("regrouped", "if true then (z,z,z) else (z,(z,z))")]:
        path = "limited/" + stem + ".lem"
        (src / path).write_text(body.replace("(w,z)", f"(w,{z})"), encoding="utf-8")
        for t in TARGETS:
            compiler(src, path, t, stem == "compose")
    expected = ("val restrict_relation_set : forall 'a. (Basic_classes.SetType 'a) => "
                "(set ('a * 'a)) -> (set 'a) -> set ('a * 'a)")
    # The pin numbers the middle type first. Lean uses order of occurrence.
    compose = ("val compose : forall 'a 'b 'c. (Basic_classes.Eq 'a) (Basic_classes.SetType 'b) "
               "(Basic_classes.SetType 'c) => (set ('b * 'a)) -> (set ('a * 'c)) -> set ('b * 'c)")
    names = [Path(p).stem for p in [root, *paths]]
    for t, flag in TARGETS.items():
        producer = [src / "bin/lem", "-print_env", "-wl", "ign", "-outdir", work, flag]
        env = dict(os.environ, LEMLIB="library")
        output = run(*producer, root, cwd=src, env=env, text=True)
        modules = [line.split()[1] for line in output.splitlines()
                   if line.startswith("module ") and line.endswith(" = struct")]
        if (sorted(modules) != sorted(n[0].upper() + n[1:] for n in names)
                or " ".join(output.split()).count(expected) != 1):
            raise ValueError(f"unexpected AxiomaticCore scope or filter signature for {t}")
        # The compiler checks complete Cmm before attempting emission.
        proc = subprocess.run([*producer, cmm], cwd=src, env=env, text=True, capture_output=True, timeout=120)
        if (" ".join(proc.stdout.split()).count(compose) != 1
                or proc.returncode != (1 if t == "isabelle" else 0)
                or (t == "isabelle" and "unrestricted set comprehension" not in proc.stderr)):
            raise ValueError(f"different Cmm signature or emission outcome for {t}")
    print("Matched both inferred schemes and the five kernel slices. Complete Cmm emits only for HOL4.")
    return [root, *paths]


def check(work, remote, native, with_images):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms",
        "+Silmaril.Logic.Lem.Shallow.Batch", "+Silmaril.Logic.Lem.Shallow.Replay")
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    probes(src, json.loads(run(*lean, "--run", HERE / "examples/Signatures.lean")))
    paths = selected_imports(src)
    if with_images:
        paths = images(src, work, paths, lean)
    compiled = compiled_standard(work) if native else []
    print(run(*lean, *compiled, "--run", HERE / "examples/SignatureImports.lean", src, *paths,
              env=driver_environment(work, coverage=True), text=True), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    parser.add_argument("--native", action="store_true", help="load the compiled Standard checker (Linux)")
    parser.add_argument("--images", action="store_true",
                        help="compare compose and restrict_relation_set, then add AxiomaticCore to the sliced link")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), str(args.repository.resolve()) if args.repository else URL, args.native, args.images)
