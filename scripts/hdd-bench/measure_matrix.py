#!/usr/bin/env python3
"""Measure local Lean HDD composition for generated dense or sparse stores.

The input is a directory containing case directories such as
``dense/S4096L32768``. Each case must contain Store.toml, Registry.jsonl and
the generated Lean tree. The script compiles generated modules with a fixed
Lean job count, then measures cache-hit rebuild, local leaf/route imports,
root import-only, three small matched range proofs, and a one-leaf edit.
Generated sources and caches remain in the supplied output tree.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile
import time
import tomllib


DECL = re.compile(r"^(?:def|theorem|opaque|abbrev|inductive|structure|class|instance)\b", re.MULTILINE)
IMPORT = re.compile(r"^(?:public )?import ([A-Za-z0-9_.]+)$", re.MULTILINE)
PAGE = re.compile(r"(def page_\d+ : Nat := 0x)([0-9a-fA-F]+)")


def positive(value: str) -> int:
    result = int(value)
    if result <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return result


def timed(argv, cwd, env, log, timeout):
    started = time.monotonic()
    status = "ok"
    with log.open("w", encoding="utf-8") as stream:
        try:
            subprocess.run(argv, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           timeout=timeout, check=True)
        except subprocess.TimeoutExpired:
            status = "timeout"
        except subprocess.CalledProcessError:
            status = "error"
    return {"status": status, "wall_seconds": time.monotonic() - started,
            "log": str(log)}


def module_name(path: Path, store: Path) -> str:
    relative = path.relative_to(store).with_suffix("")
    return ".".join(relative.parts)


def source_inventory(store: Path):
    return {module_name(path, store): path for path in store.rglob("*.lean")}


def decl_count(paths):
    return sum(len(DECL.findall(path.read_text(encoding="utf-8"))) for path in paths)


def generated_command(args, source, target, store):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(store), str(args.core_path))))
    return [args.lean, f"-j{args.jobs}", f"-R{store}", "-DwarningAsError=true",
            "-o", str(target), str(source)], env


def compile_sources(args, store, paths, folder, tag):
    rows = []
    for source in paths:
        target = source.with_suffix(".olean")
        command, env = generated_command(args, source, target, store)
        rows.append(timed(command, store, env, folder / f"{tag}-{source.stem}.log", args.timeout))
    return rows


def topology(store):
    rows = [json.loads(line) for line in (store / "Registry.jsonl").read_text().splitlines() if line]
    leaves = [row for row in rows if row["kind"] == "leaf_blob"]
    with (store / "Store.toml").open("rb") as stream:
        metadata = tomllib.load(stream)
    return rows, leaves, metadata


def source_order(store):
    paths = list(store.rglob("*.lean"))
    def key(path):
        match = re.search(r"Tile_(\d+)_", path.name)
        if path.name.startswith("Leaf_"):
            level = 0
        elif match:
            level = int(match.group(1))
        else:
            level = 10_000
        return level, str(path)
    return sorted(paths, key=key)


def write_module(path: Path, imports, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("module\n" + "".join(f"public import {name}\n" for name in imports) +
                    "\npublic section\n" + body + "\n", encoding="utf-8")


def lean_module(args, source, root, folder, tag):
    target = folder / f"{tag}.olean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(root), str(args.core_path), str(folder))))
    return timed([args.lean, f"-j{args.jobs}", f"--root={folder}", "-DwarningAsError=true",
                  "-o", str(target), str(source)], folder, env, folder / f"{tag}.log", args.timeout)


def case(args, store, density, output):
    rows, leaves, metadata = topology(store)
    sources = source_inventory(store)
    ordered = source_order(store)
    root_module = metadata["module"]
    root_source = store / metadata["source_path"]
    leaf = leaves[0]
    leaf_module = leaf["module"]
    leaf_source = store / leaf["source_path"]
    route_module = next(
        row["module"]
        for row in rows
        for binding in row.get("bindings", [])
        if binding.get("target") == leaf_module
    )
    case_out = output / density / store.name
    case_out.mkdir(parents=True, exist_ok=True)
    result = {"density": density, "store": str(store), "sector_bytes": metadata["layout"]["page_size"],
              "leaf_bytes": metadata["layout"]["leaf_bytes"], "fanout": metadata["layout"]["fanout"],
              "modules": len(rows), "declarations": decl_count(ordered), "phases": {}}
    clean = compile_sources(args, store, ordered, case_out, "clean")
    result["phases"]["generated_clean"] = {"status": "ok" if all(r["status"] == "ok" for r in clean) else "error",
                                            "wall_seconds": sum(r["wall_seconds"] for r in clean),
                                            "declarations": decl_count(ordered)}
    cached = compile_sources(args, store, ordered, case_out, "cached")
    result["phases"]["generated_cache_hit"] = {"status": "ok" if all(r["status"] == "ok" for r in cached) else "error",
                                                "wall_seconds": sum(r["wall_seconds"] for r in cached)}
    local = case_out / "local"
    local.mkdir(exist_ok=True)
    leaf_import = local / "LeafImport.lean"
    route_import = local / "RouteImport.lean"
    root_import = local / "RootImport.lean"
    write_module(leaf_import, (leaf_module,), f"example : True := by trivial\n")
    write_module(route_import, (route_module,), f"example : True := by trivial\n")
    write_module(root_import, (root_module,), f"example : True := by trivial\n")
    result["phases"]["leaf_import"] = lean_module(args, leaf_import, store, local, "leaf-import")
    result["phases"]["route_import"] = lean_module(args, route_import, store, local, "route-import")
    result["phases"]["root_import"] = lean_module(args, root_import, store, local, "root-import")
    source_bytes = Path(args.inputs[density]).read_bytes()
    expected = lambda offset, width: int.from_bytes(source_bytes[offset:offset + width], "little")
    proof_rows = []
    for name, offset in (("near", 0), ("late", max(0, metadata["layout"]["leaf_bytes"] - 8)),
                         ("cross-branch", metadata["layout"]["leaf_bytes"] - 4)):
        proof_source = local / f"{name}.lean"
        write_module(proof_source, (root_module,),
                     f"open {root_module}\nexample : (tree.readRange {offset} 8).read 0 8 = {expected(offset, 8)} := by decide +kernel\n")
        proof_rows.append(dict(name=name, offset=offset,
                               **lean_module(args, proof_source, store, local, f"proof-{name}")))
    result["phases"]["matched_ranges"] = proof_rows
    edited = leaf_source.read_text(encoding="utf-8")
    match = PAGE.search(edited)
    if match:
        old = int(match.group(2), 16)
        replacement = f"{match.group(1)}{old ^ 1:x}"
        leaf_source.write_text(edited[:match.start()] + replacement + edited[match.end():], encoding="utf-8")
        affected = [leaf_source]
        changed = leaf_module
        reverse = defaultdict(list)
        for name, path in sources.items():
            imports = IMPORT.findall(path.read_text(encoding="utf-8"))
            for imported in imports:
                reverse[imported].append(name)
        queue = deque([changed])
        seen = {changed}
        while queue:
            current = queue.popleft()
            for parent in reverse[current]:
                if parent not in seen:
                    seen.add(parent)
                    queue.append(parent)
        affected = [sources[name] for name in seen]
        affected.sort(key=lambda path: source_order(store).index(path))
        edit_rows = compile_sources(args, store, affected, case_out, "edit")
        result["phases"]["one_leaf_edit"] = {
            "status": "ok" if all(r["status"] == "ok" for r in edit_rows) else "error",
            "wall_seconds": sum(r["wall_seconds"] for r in edit_rows),
            "changed_leaf": leaf_module, "affected_modules": [module_name(path, store) for path in affected],
            "affected_count": len(affected), "metadata_files": [str(store / "Store.toml"),
                                                                   str(store / leaf["metadata_path"]),
                                                                   str(store / "Registry.jsonl")],
            "route_module": route_module,
            "ancestor_modules": [module_name(path, store) for path in affected if path != leaf_source],
        }
        leaf_source.write_text(edited, encoding="utf-8")
    else:
        result["phases"]["one_leaf_edit"] = {"status": "unmeasured", "reason": "first leaf has no page declaration"}
    return result


def main(args):
    args.output.mkdir(parents=True, exist_ok=False)
    shared = args.output / "shared"
    shared.mkdir()
    shared_row = timed([args.lake, "build", "--wfail", "Silmaril.Machine.HDD.Thms"],
                       args.repo, os.environ.copy(), shared / "core.log", args.timeout)
    (args.output / "shared-build.json").write_text(json.dumps(shared_row, indent=2) + "\n")
    results = []
    summary = {"shared_build": shared_row, "cases": results, "fixed_jobs": args.jobs}
    summary_path = args.output / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    for density in args.densities:
        root = args.matrix / density
        for store in sorted(root.glob("S*L*")):
            results.append(case(args, store, density, args.output))
            summary_path.write_text(json.dumps(summary, indent=2) + "\n")
            print(json.dumps(results[-1], sort_keys=True), flush=True)
    return int(shared_row["status"] != "ok" or any(c["phases"]["generated_clean"]["status"] != "ok" for c in results))


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--matrix", type=Path, required=True)
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--repo", type=Path, default=Path.cwd())
parser.add_argument("--core-path", type=Path, required=True)
parser.add_argument("--lake", default="lake")
parser.add_argument("--lean", default="lean")
parser.add_argument("--jobs", type=positive, default=1)
parser.add_argument("--timeout", type=positive, default=120)
parser.add_argument("--input-dense", type=Path)
parser.add_argument("--input-sparse", type=Path)
parser.add_argument("--densities", default="dense,sparse")
args = parser.parse_args()
args.densities = tuple(args.densities.split(","))
args.inputs = {"dense": args.input_dense, "sparse": args.input_sparse}
if any(args.inputs.get(density) is None for density in args.densities):
    parser.error("supply --input-dense and --input-sparse for selected densities")
raise SystemExit(main(args))
