#!/usr/bin/env python3
"""Check complete pinned roots and reduced Set slices using Standard.mathematical."""

import argparse
import json
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch
from collection_sites import LEAN, ROOTS
from library.basic import write_slice


def patterns(work, src):
    dest = work / "patterns"
    dest.mkdir()
    # Use the original line numbers except for the reduced import list.
    for name, ranges in {
        "bool": [(15, 19), (21, 21), (23, 23)],
        "basic_classes": [(22, 25), (55, 55), (62, 63), (70, 73), (77, 78),
                          (86, 86), (166, 166), (172, 175), (263, 265), (267, 269)],
        "num": [(33, 35), (233, 241)],
        "set": [(65, 75), (164, 171), (183, 188), (204, 204), (215, 308)],
    }.items():
        file = dest / f"{name}.lem"
        write_slice(src, f"library/{name}.lem", file, ranges)
        imports = {"basic_classes": "Bool", "set": "Bool Basic_classes Num"}
        if name in imports:
            file.write_bytes(f"open import {imports[name]}".encode() + file.read_bytes())
    return dest


def enumeration(work, src):
    """Use the original bodies and claim sites, with reduced imports for mutation tests."""
    dest = work / "enumeration"
    dest.mkdir()
    for name, imports, ranges in [
        ("bool", "", [(15, 19), (21, 21), (23, 23), (35, 39), (41, 41), (43, 43),
                     (58, 62), (64, 64), (66, 66), (81, 85), (87, 88), (105, 110), (112, 113)]),
        ("basic_classes", "Bool", [(22, 25), (55, 55), (57, 57), (59, 59), (62, 65), (70, 73), (77, 78),
                                   (86, 86), (132, 133), (137, 148), (166, 166),
                                   (173, 174), (196, 204), (263, 269), (275, 278)]),
        ("num", "Bool Basic_classes", [(33, 35), (233, 233), (239, 254), (276, 290)]),
        ("list", "Bool Basic_classes", [(34, 34), (86, 105), (113, 127), (317, 323), (993, 995)]),
        ("sorting", "Basic_classes List", [(106, 121), (141, 142), (153, 155), (161, 161)]),
        ("set", "Bool Basic_classes Num", [(51, 52), (56, 59), (86, 106), (113, 113),
            (119, 120), (124, 127), (133, 134), (139, 142), (150, 151), (156, 157),
            (164, 176), (183, 197), (332, 337), (347, 358), (393, 394), (397, 398), (405, 406),
            (419, 420), (422, 424),
            (476, 476), (478, 479), (486, 486), (493, 493), (497, 498), (505, 505)]),
        ("set_extra", "Bool Basic_classes List Sorting Set Num",
            [(20, 21), (23, 24), (27, 28), (83, 95), (106, 119), (125, 135)]),
    ]:
        file = dest / f"{name}.lem"
        write_slice(src, f"library/{name}.lem", file, ranges)
        if imports:
            file.write_bytes(f"open import {imports}".encode() + file.read_bytes())
    return dest


def comprehension(work, src):
    """Keep the five original bodies and all thirteen claims in a smaller import graph."""
    dest = work / "comprehension"
    dest.mkdir()
    for name, imports, ranges in [
        ("bool", "", [(15, 19), (21, 21), (23, 23), (35, 39), (41, 41), (43, 43), (105, 110), (112, 113)]),
        ("basic_classes", "Bool", [(22, 25), (55, 55), (57, 57), (59, 59), (62, 65), (70, 73),
                                   (77, 78), (86, 86), (166, 166), (173, 174), (263, 269), (328, 334), (350, 352)]),
        ("function", "", [(27, 28), (31, 31)]),
        ("num", "Basic_classes", [(33, 35), (52, 54), (62, 64), (85, 87), (233, 233), (239, 241),
                                  (292, 300), (312, 320), (331, 339)]),
        ("set", "Bool Basic_classes Num Function", [(51, 52), (56, 59), (113, 113), (119, 120),
            (150, 151), (444, 444), (447, 447), (451, 452), (455, 459), (513, 514), (521, 525),
            (535, 535), (538, 538), (543, 544), (616, 616), (621, 621), (624, 624), (627, 630),
            (637, 637), (642, 642), (644, 645), (649, 650)]),
    ]:
        file = dest / f"{name}.lem"
        write_slice(src, f"library/{name}.lem", file, ranges)
        if imports:
            file.write_bytes(f"open import {imports}".encode() + file.read_bytes())
    return dest


def iteration(work, src):
    """Original set loops, image, dictionaries and eleven closed assertions."""
    dest = work / "iteration"
    dest.mkdir()
    for name, imports, ranges in [
        ("bool", "", [(15, 19), (21, 21), (23, 23), (35, 39), (41, 41), (43, 43), (105, 110), (112, 113)]),
        ("basic_classes", "Bool", [(22, 25), (55, 55), (57, 57), (59, 59), (62, 65), (70, 73),
                                   (77, 78), (86, 86), (166, 166), (173, 174), (263, 269)]),
        ("num", "Basic_classes Bool", [(33, 35), (43, 45), (52, 54), (62, 64), (81, 83), (123, 125),
            (137, 140), (233, 241), (292, 300), (331, 339), (355, 363), (418, 426), (479, 487),
            (587, 595), (647, 655)]),
        ("set", "Basic_classes Bool Num", [(51, 52), (56, 59), (113, 113), (119, 120), (316, 316),
            (318, 319), (393, 393), (397, 398), (412, 412), (513, 514), (521, 522), (668, 687)]),
        ("set_extra", "Basic_classes Num Set", [(146, 152), (156, 158)]),
    ]:
        file = dest / f"{name}.lem"
        write_slice(src, f"library/{name}.lem", file, ranges)
        if imports:
            file.write_bytes(f"open import {imports}".encode() + file.read_bytes())
    return dest


def split(work, src):
    """Original pair dictionaries, strict filters and split_simple."""
    dest = work / "split"
    dest.mkdir()
    for name, imports, ranges in [
        ("bool", "", [(15, 19), (21, 21), (23, 23), (35, 39), (41, 41), (43, 43),
                     (58, 62), (64, 64), (66, 66), (105, 110), (112, 113)]),
        ("basic_classes", "Bool", [(22, 25), (55, 55), (57, 57), (59, 59), (62, 65), (70, 73),
            (77, 78), (86, 86), (132, 133), (137, 148), (166, 166), (173, 174), (196, 204),
            (263, 269), (313, 314), (320, 320), (323, 352)]),
        ("num", "Basic_classes Bool", [(33, 35), (123, 125), (418, 477)]),
        ("set", "Basic_classes Bool Num", [(51, 52), (56, 59), (113, 113), (119, 120), (347, 352), (374, 384)]),
    ]:
        file = dest / f"{name}.lem"
        write_slice(src, f"library/{name}.lem", file, ranges)
        if imports:
            file.write_bytes(f"open import {imports}".encode() + file.read_bytes())
    return dest


def kernel(work, src, run):
    """Reparse selected declarations with both Boolean printer directives."""
    spans = {
        "bool": [(15, 19), (21, 21), (23, 23), (35, 39), (41, 41), (43, 43),
                 (58, 62), (64, 64), (66, 66), (105, 110), (112, 113)],
        "basic_classes": [(86, 86), (166, 166), (173, 174), (263, 265), (267, 269)],
        "num": [(33, 35), (233, 233), (239, 241)],
        "set": [(113, 113), (119, 120), (124, 124), (127, 127), (316, 316), (318, 319),
                (326, 326), (393, 394), (397, 398), (405, 406), (415, 418), (425, 426),
                (476, 476), (478, 479), (487, 487), (493, 493), (497, 498), (506, 506)],
        "set_extra": [(20, 21), (23, 24), (33, 33), (68, 76)],
    }
    imports = {"set": "Bool Basic_classes Num", "set_extra": "Basic_classes Num Set"}
    inputs = []
    for name, ranges in spans.items():
        path = name + ".lem"
        lines = (src / "library" / path).read_bytes().decode().splitlines()
        rows = [f"open import {imports[name]}"] if name in imports else []
        rows.extend(line for a, b in ranges for line in lines[a - 1:b])
        text = json.dumps("\n".join(rows), ensure_ascii=False)
        inputs.append(f'"{path}" => {text}')
    file = work / "CollectionInput.lean"
    file.write_text("""module
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
namespace Silmaril.Logic.Lem.Tests.Collections
open scoped Shallow
set_option maxRecDepth 60000
@[expose] public def files := lem_files% [
""" + ",\n".join(inputs) + "]\nend Silmaril.Logic.Lem.Tests.Collections\n", encoding="utf-8")
    run(*LEAN, "-R", work, "-o", file.with_suffix(".olean"), file)
    run(*LEAN, HERE / "library/collections/Certificates.lean")
    print("Kernel checked 15 HOL4 and 12 Isabelle collection claims with reduced imports.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", help="local upstream Git repository")
    parser.add_argument("--check", choices=(*ROOTS, "Set_extra_arb", "Set_extra_isa", "patterns", "enumeration", "comprehension", "iteration", "split", "kernel"), nargs="+",
                        default=["Relation", "Set_extra_isa", "Set_extra_arb", "Map_extra",
                                 "Map", "Set", "Set_helpers", "patterns", "enumeration"])
    parser.add_argument("--jobs", type=int, default=1, help="number of concurrent root links")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, str(Path(args.repo).resolve()) if args.repo else URL)
        print(f"Checking Lem {REV}", flush=True)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(filter(None, [tmp, os.getenv("LEAN_PATH")]))}

        def run(*args):
            subprocess.run(args, cwd=ROOT, env=env, check=True)

        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Collections.Client.Thms",
            "+Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Thms",
            "+Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases.Thms",
            "+Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws.Thms",
            "+Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Thms",
            "+Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Closed",
            "+Silmaril.Logic.Lem.Library.Numbers.Fields.Defs")
        if "kernel" in args.check:
            run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Shallow.Batch")
            kernel(work, src, run)
            args.check = [name for name in args.check if name != "kernel"]
            if not args.check:
                return
        for name in ("tests/lem/library/numbers/Logical", "tests/lem/standard/Logical"):
            output = work / f"{name}.olean"
            output.parent.mkdir(parents=True, exist_ok=True)
            run(*LEAN, "-o", output, f"{name}.lean")

        tasks = []
        for name in dict.fromkeys(args.check):
            slices = {"patterns": patterns, "enumeration": enumeration, "comprehension": comprehension,
                      "iteration": iteration, "split": split}
            directory = slices[name](work, src) if name in slices else src / "library"
            targets = {"Set_extra_arb": ["hol"], "Set_extra_isa": ["isabelle"]}
            for target in targets.get(name, ["hol", "isabelle"]):
                tasks.append((directory, name, target))

        def check(task):
            directory, name, target = task
            try:
                run(*LEAN, "--run", HERE / "library/CollectionRoots.lean", directory, name, target)
            except subprocess.CalledProcessError:
                return f"{name} ({target})"
            return None

        with ThreadPoolExecutor(args.jobs) as pool:
            failures = list(filter(None, pool.map(check, tasks)))
        if failures:
            raise SystemExit("Failed collection checks: " + ", ".join(failures))


if __name__ == "__main__":
    main()
