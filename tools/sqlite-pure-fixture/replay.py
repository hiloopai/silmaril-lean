#!/usr/bin/env python3
"""Build the pinned SQLite profiles and export audited pure IR target inputs."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tomllib
from zipfile import ZipFile

from scan import run, scan

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
MATRIX_REV = "a29561a4a16ee37a98e569412a4b8ede52e47793"
MATRIX_PATH = "reports/sqlite/elf-comparison/build.py"
STOCK_COMPARISONS = [
    ("corpus", "matrix-3.54.1-clang"),
    ("matrix-3.54.1-gcc", "matrix-3.54.1-clang"),
    ("matrix-3.50.4-gcc", "matrix-3.50.4-clang"),
    ("matrix-3.46.1-gcc", "matrix-3.46.1-clang"),
]
LLVM_INSN = re.compile(r"^\s*([\da-f]+):\s+((?:[\da-f]{2}[ \t]+)+)\S")


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def stage_sources(work, version):
    releases = tomllib.loads((REPO / "corpus/sqlite/releases.toml").read_text())
    release = releases[version]
    src = work / version / "source"
    src.mkdir(parents=True)
    names = ("sqlite3.c", "sqlite3.h")
    if version == "3.54.1":
        vendored = REPO / "corpus/sqlite/upstream" / release["root"]
        pins = dict(line.split()[::-1] for line in (REPO / "corpus/sqlite/upstream.sha256").read_text().splitlines())
        for name in names:
            data = (vendored / name).read_bytes()
            if sha256(data).hexdigest() != pins[f"upstream/{release['root']}/{name}"]:
                raise ValueError(f"vendored source digest mismatch: {name}")
            (src / name).write_bytes(data)
    else:
        archive = work / f"sqlite-{version}.zip"
        subprocess.run(["curl", "--fail", "--location", "--retry", "2", "--max-time", "60",
                        "--output", archive, release["url"]], check=True)
        if sha256(archive.read_bytes()).hexdigest() != release["sha256"]:
            raise ValueError(f"archive digest mismatch: {version}")
        with ZipFile(archive) as upstream:
            for name in names:
                (src / name).write_bytes(upstream.read(f"{release['root']}/{name}"))


def build(work, jobs):
    work.mkdir(parents=True)
    compiler = shutil.which("clang-19")
    if not compiler:
        raise ValueError("clang-19 is required")
    bin_dir = work / "bin"
    bin_dir.mkdir()
    (bin_dir / "clang").symlink_to(compiler)
    os.environ["PATH"] = f"{bin_dir}:{os.environ['PATH']}"
    builder = work / "matrix.py"
    builder.write_text(run("git", "-C", REPO, "show", f"{MATRIX_REV}:{MATRIX_PATH}"))
    matrix = runpy.run_path(str(builder))
    versions = ("3.54.1", "3.50.4", "3.46.1")
    for version in versions:
        stage_sources(work, version)

    matrix_jobs = [(profile, work / version) for version in versions for profile in ("gcc-O2", "clang-O2")]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda item: matrix["compile_one"](*item), matrix_jobs))

    diagnostic = work / "no-inline"
    diagnostic.mkdir()
    for cc in ("gcc", "clang-19"):
        flags = ["-O2", "-fno-inline", "-g0", "-m64", "-march=x86-64", "-mtune=generic",
                 "-fPIC", "-fno-builtin", "-fno-lto", "-pthread"]
        defines = [f"-D{key}={value}" for key, value in matrix["DEFINES"].items()]
        subprocess.run([cc, *flags, *defines, "-shared", "-Wl,-soname,libsqlite3.so.0",
                        "../3.54.1/source/sqlite3.c", "-o", f"{cc}.so", "-lm"],
                       cwd=diagnostic, env=matrix["ENV"], check=True)


def cross_check(path, row, llvm):
    start = row["address"]
    asm = run(llvm, "-dz", "--x86-asm-syntax=intel", f"--start-address={start}",
              f"--stop-address={start + row['size']}", path)
    decoded = {}
    for line in asm.splitlines():
        match = LLVM_INSN.match(line)
        if match:
            decoded[int(match[1], 16) - start] = bytes.fromhex(match[2]).hex()
    expected = {insn["offset"]: insn["bytes"] for insn in row["decode"]}
    if decoded != expected:
        raise ValueError(f"{path}: LLVM instruction boundary disagreement for {row['name']}")


def eligibility(rows):
    return {row["name"]: row for row in rows if row["category"] in {"A", "B"}}


def compare(left, right):
    common = sorted(left.keys() & right.keys())
    same_bytes = [name for name in common if left[name]["body_hex"] == right[name]["body_hex"]]
    different_sequence = [name for name in common if left[name]["normalized"] != right[name]["normalized"]]
    return {"shared": common, "same_bytes": same_bytes, "different_sequence": different_sequence}


def replay(spec, work, out, corpus_only, llvm):
    out.mkdir(parents=True, exist_ok=True)
    by_profile = {}
    for profile, pin in spec["profiles"].items():
        if corpus_only and profile != "corpus":
            continue
        path = (REPO if pin["vendored"] else work) / pin["path"]
        if sha256(path.read_bytes()).hexdigest() != pin["sha256"]:
            raise ValueError(f"{profile}: ELF digest mismatch")
        include = {target["symbols"].get(profile, target["name"]) for target in spec["targets"]}
        census = scan(path, include)
        for row in census["symbols"]:
            bound = spec["diagnostic_loop_bounds"].get(row["name"])
            if profile.startswith("diagnostic-") and row["category"] == "cycle" and bound:
                row.update(category="B", blockers=[], loop_bound=bound)
            if row["name"] in {"sqliteErrorFromPosixError", "sqliteErrorFromPosixError.constprop.0"} \
                    and row["category"] == "B":
                row["fixed_argument"] = {"sqliteIOErr": 3850}
                if row["kind"] == "local-exact":
                    row["kind"] = "local-specialization"
        census["categories"] = dict(Counter(row["category"] for row in census["symbols"]))
        counts = [census["symbol_rows"], census["nonzero_extents"],
                  *(census["categories"].get(cls, 0) for cls in ("A", "B", "C", "cycle"))]
        if counts != pin["counts"]:
            raise ValueError(f"{profile}: expected {pin['counts']}, observed {counts}")
        if llvm:
            for row in census["symbols"]:
                if row["category"] in {"A", "B"}:
                    cross_check(path, row, llvm)
        write_json(out / f"{profile}.json", census)
        by_profile[profile] = census

    rows = {profile: eligibility(census["symbols"]) for profile, census in by_profile.items()}
    stock = [set(items) for profile, items in rows.items() if not profile.startswith("diagnostic-")]
    targets = []
    for target in spec["targets"]:
        bodies = {}
        for profile, census in by_profile.items():
            symbol = target["symbols"].get(profile, target["name"])
            bodies[profile] = [row for row in census["symbols"] if row["name"] == symbol]
        targets.append({**target, "bodies": bodies})
    summary = {
        "profiles": {profile: spec["profiles"][profile] for profile in by_profile},
        "abi": "SysV AMD64",
        "targets": targets,
        "shared_stock_candidates": sorted(set.intersection(*stock)),
        "comparisons": {f"{left} vs {right}": compare(rows[left], rows[right])
                        for left, right in STOCK_COMPARISONS if left in rows and right in rows},
    }
    write_json(out / "targets.json", summary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="new build directory (unused with --corpus-only)")
    parser.add_argument("out", type=Path, help="directory for the census and target JSON")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--corpus-only", action="store_true")
    mode.add_argument("--reuse-builds", action="store_true")
    parser.add_argument("--llvm", help="check instruction boundaries using this LLVM objdump executable")
    parser.add_argument("--jobs", type=int, default=4, help="parallel matrix builds")
    args = parser.parse_args()
    spec = json.loads((HERE / "fixture.json").read_text())
    if not (args.corpus_only or args.reuse_builds):
        build(args.work.resolve(), args.jobs)
    replay(spec, args.work.resolve(), args.out, args.corpus_only, args.llvm)


if __name__ == "__main__":
    main()
