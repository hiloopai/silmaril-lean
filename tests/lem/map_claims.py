#!/usr/bin/env python3
"""Kernel-replay pinned Map and Map_extra claims in batches with reduced imports."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch
from collection_sites import LEAN

# Inclusive line ranges. Keep the selected declarations verbatim, changing
# only the imports and omitting unused declarations between ranges.
DEPENDENCIES = {
    "Bool": ("", [(15, 23), (35, 43), (58, 66), (105, 113)]),
    "Basic_classes": ("Bool", [(22, 25), (55, 59), (62, 63), (77, 78), (86, 86),
                               (166, 166), (173, 174), (263, 269), (275, 278)]),
    "Num": ("Bool Basic_classes", [(33, 35), (233, 233), (239, 249)]),
    "Function": ("", [(77, 78)]),
    "Tuple": ("", [(62, 66)]),
    "List": ("", [(317, 322)]),
    "Maybe": ("Bool Basic_classes", [(15, 17), (35, 35), (47, 52)]),
    "Set": ("Bool Basic_classes", [(51, 52), (56, 59), (113, 113), (183, 183)]),
}
COMMON = [(14, 14), (44, 50), (56, 56), (71, 71)]
EQUALITY = [(26, 26), (32, 37)]
MEMBER = [(181, 181), (214, 215)]
FOLD = [(146, 147)]
GROUPS = {
    "laws": ("Maybe Set", MEMBER + [(119, 119), (132, 133), (225, 226)]),
    "update": ("Num", EQUALITY + [(85, 89), (103, 109)]),
    "commute": ("Num", EQUALITY + [(90, 95)]),
    "image": ("Num", EQUALITY + [(289, 289), (296, 297)]),
    "lookup": ("Num Maybe", [(119, 119), (125, 130)]),
    "member": ("Num Set", MEMBER + [(221, 223)]),
    "quantifiers": ("Num Function Maybe Tuple", [
        (16, 17), (63, 64), (76, 78), (119, 119), (163, 163), (168, 169), (232, 236), (241, 253),
    ]),
    "delete": ("Num Set", EQUALITY + MEMBER + [(103, 104), (260, 261), (265, 267), (271, 273)]),
    "size": ("Num Set", [(85, 86), (181, 181), (309, 310), (315, 316)]),
    "fromList": ("Num List", EQUALITY + FOLD + [(152, 156)]),
    "graph": ("Num List Set", FOLD + [(163, 163), (173, 177)]),
    "domain": ("Num List Set", FOLD + [(181, 181), (188, 192)]),
    "range": ("Num List Set", FOLD + [(195, 195), (204, 207)]),
    "find": ("Num Maybe", [(119, 119)]),
}
REFUTED = {"all_0", "all_2", "any_1", "any_3"}
CLAIM = re.compile(r"^(?:assert|lemma|theorem)\s+(\w+)\s*:", re.MULTILINE)


def batch(src, group):
    deps, spans = GROUPS[group]
    imports = "Bool Basic_classes " + deps
    files = {n: DEPENDENCIES[n] for n in imports.split()}
    files["Map"] = (imports, sorted(COMMON + spans))
    if group == "find":
        files["Assert_extra"] = ("", [(17, 17)])
        files["Map_extra"] = ("Bool Basic_classes Num Maybe Assert_extra Map", [(17, 18), (25, 26)])
    inputs = []
    sites = []
    candidates = []
    for module, (imports, spans) in files.items():
        path = module.lower() + ".lem"
        source = (src / path).read_text(encoding="utf-8").splitlines()
        lines = ["open import " + imports] if imports else []
        lines.extend(line for lo, hi in spans for line in source[lo - 1:hi])
        text = "\n".join(lines)
        inputs.append(f'"{path}" => {json.dumps(text, ensure_ascii=False)}')
        sites.extend((module, name) for name in CLAIM.findall(text))
        if module in ("Map", "Map_extra"):
            candidates.extend(int(n) for n in re.findall(r"\b[0-9]+\b", text))
    candidates = list(dict.fromkeys(candidates))
    rows = [f'(["{mod}", "{key}"], {str(key not in REFUTED).lower()})' for mod, key in sites]
    return sites, """module
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
namespace Silmaril.Logic.Lem.Tests.Maps
open scoped Shallow
set_option maxRecDepth 150000
@[expose] public def files := lem_files% [
""" + ",\n".join(inputs) + f"""]
@[expose] public def candidates : List Nat := {candidates}
@[expose] public def rows : List (Elaboration.Key × Bool) := [
""" + ",\n".join(rows) + "]\nend Silmaril.Logic.Lem.Tests.Maps\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", help="local upstream Git repository")
    parser.add_argument("--group", choices=GROUPS, nargs="+", default=list(GROUPS))
    parser.add_argument("--jobs", type=int, default=1, help="number of concurrent batches")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(Path(args.repo).resolve()) if args.repo else URL) / "library"
        print(f"Checking Lem {REV}", flush=True)
        batches = {g: batch(src, g) for g in GROUPS}
        all_sites = []
        for mod in ("Map", "Map_extra"):
            text = (src / (mod.lower() + ".lem")).read_text(encoding="utf-8")
            # The pinned Map_extra comments out the fromSet and fold assertions.
            active = re.sub(r"\(\*.*?\*\)", "", text, flags=re.DOTALL)
            all_sites.extend((mod, key) for key in CLAIM.findall(active))
        sites = [site for rows, _ in batches.values() for site in rows]
        if len(set(all_sites)) != 43 or sorted(all_sites) != sorted(sites):
            raise SystemExit("batches must partition the 43 original Map and Map_extra claims")

        def run(*cmd, directory=work):
            paths = [str(directory), str(work), os.getenv("LEAN_PATH", "")]
            env = {**os.environ, "LEAN_PATH": os.pathsep.join(filter(None, paths))}
            subprocess.run(cmd, cwd=ROOT, env=env, check=True)

        maps = "+Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps"
        api = maps + (".Lowering.Thms" if "quantifiers" in args.group else ".Thms")
        run("lake", "build", "--wfail", api, "+Silmaril.Logic.Lem.Shallow.Batch")
        helpers = Path("tests/lem/library/collections/MapCertificates.lean")
        (work / helpers).parent.mkdir(parents=True)
        run(*LEAN, "-o", (work / helpers).with_suffix(".olean"), helpers)

        def check(group):
            directory = work / group
            directory.mkdir()
            rows, source = batches[group]
            file = directory / "MapInput.lean"
            file.write_text(source, encoding="utf-8")
            try:
                run(*LEAN, "-R", directory, "-o", file.with_suffix(".olean"), file, directory=directory)
                replay = HERE / "library/collections/MapReplay.lean"
                if group == "quantifiers":
                    output = (work / helpers).with_name("MapReplay.olean")
                    run(*LEAN, "-o", output, replay, directory=directory)
                    run(*LEAN, replay.with_name("MapLowering.lean"), directory=directory)
                    print("Kernel checked both Map definitions, printers and lowerings.", flush=True)
                else:
                    run(*LEAN, replay, directory=directory)
            except subprocess.CalledProcessError:
                return group
            print(f"{group}: kernel checked {len(rows)} signs on each target", flush=True)
            return None

        with ThreadPoolExecutor(args.jobs) as pool:
            failures = list(filter(None, pool.map(check, dict.fromkeys(args.group))))
        if failures:
            raise SystemExit("Failed Map batches: " + ", ".join(failures))


if __name__ == "__main__":
    main()
