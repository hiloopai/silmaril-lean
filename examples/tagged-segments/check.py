#!/usr/bin/env python3
"""Disposable external re-read and mutation runner for TaggedSegmentDemo."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

EXPECTED = "92984ec3ee05a8c8aa3f1bfc10355016e5d805863aeda5e5b31df53520b17b99"


def run(args: list[str], root: Path, fail: bool = False) -> str:
    p = subprocess.run(args, cwd=root, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if (p.returncode != 0) != fail:
        raise SystemExit(p.stdout)
    return p.stdout


def fail_with_output(message: str, output: str) -> None:
    raise SystemExit(f"{message}\n{output}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    source_root = args.root.resolve()
    if not (source_root / ".git").exists() and not (source_root / ".git").is_file():
        raise SystemExit("refusing to mutate a path without a Git worktree")
    status = subprocess.run(
        ["git", "-C", str(source_root), "status", "--porcelain", "--untracked-files=all"],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if status.returncode != 0:
        fail_with_output("could not inspect the supplied Git worktree", status.stdout)
    if status.stdout:
        fail_with_output("supplied Git worktree is not clean", status.stdout)
    with tempfile.TemporaryDirectory(prefix="tagged-segments-copy-") as parent:
        disposable = Path(parent) / "repo"
        shutil.copytree(source_root, disposable, ignore=shutil.ignore_patterns(".git", ".lake", "build"))
        root = disposable
        if (root / ".lake").exists() or (root / "build").exists():
            raise SystemExit("disposable copy unexpectedly contains build state")
        source = root / "examples/tagged-segments/jsonl-1202.jsonl"
        tool = root / "tools/json-partition/json_partition.py"
        data = source.read_bytes()
        if len(data) != 1202 or hashlib.sha256(data).hexdigest() != EXPECTED:
            raise SystemExit("fixture identity mismatch")
        with tempfile.TemporaryDirectory(dir=root / "examples/tagged-segments") as td:
            manifest = Path(td) / "manifest.json"
            run(["python3", str(tool), "generate", str(source), "--format", "jsonl",
                 "--inline-bytes", "-o", str(manifest)], root)
            report = json.loads(run(["python3", str(tool), "check", str(manifest), str(source)], root))
            if any(report[key] for key in ("schema", "coverage", "fidelity", "shape", "views", "metadata")):
                fail_with_output("external manifest check rejected the fixture", json.dumps(report, indent=2))
            pages = json.loads(run(["python3", str(tool), "pages", str(manifest), "--page-size", "512"], root))
            if pages["cuts"] != [{"boundary": 512, "token": 88, "cut": 9}]:
                fail_with_output("external page layout disagreed with the pinned fixture", json.dumps(pages, indent=2))
        run(["lake", "build", "--wfail", "TaggedSegmentDemo"], root)
        theorem_line = next(i for i, line in enumerate(
            (root / "examples/tagged-segments/Demo.lean").read_text().splitlines(), 1)
            if line.startswith("theorem projected_acceptance"))
        original = data
        mutated = bytearray(data)
        mutated[512] ^= 1
        source.write_bytes(mutated)
        try:
            output = run(["lake", "build", "--wfail", "TaggedSegmentDemo"], root, fail=True)
            expected_line = f"examples/tagged-segments/Demo.lean:{theorem_line}:"
            if (expected_line not in output or
                    "Tactic `decide` proved that the proposition" not in output or
                    "Segment.projectLeaves tagged" not in output):
                raise SystemExit("mutation did not fail at projected_acceptance\n" + output)
        finally:
            source.write_bytes(original)
        if hashlib.sha256(source.read_bytes()).hexdigest() != EXPECTED:
            raise SystemExit("fixture was not restored exactly")
        run(["lake", "build", "--wfail", "TaggedSegmentDemo"], root)
        print("disposable re-read, positive build, expected mutation rejection, restoration passed")


if __name__ == "__main__":
    main()
