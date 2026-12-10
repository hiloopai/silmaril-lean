#!/usr/bin/env python3
"""Compare Lem source ASTs and count upstream grammar reductions on successful parses."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
URL = "https://github.com/rems-project/lem.git"
REV = "3802cb04b53d5f1096a464e51ecbfb2a750a7ccd"
REJECTED = {"tests/backends/renames.lem", "tests/val_spec.lem"}
# ocamlyacc numbers source rules from 1. Bin/Hex have no lexer rules.
# The disconnected semi_backtickstrings productions are never reduced.
REACHABLE = set(range(1, 377)) - {59, 60, 362, 363, 364, 365, 366}


def run(*args, cwd=ROOT, **kwargs):
    return subprocess.check_output(args, cwd=cwd, **kwargs)


def fetch(work, remote):
    src = work / "lem"
    run("git", "init", "-q", src)
    run("git", "fetch", "-q", "--depth=1", remote, REV, cwd=src)
    run("git", "-c", "core.autocrlf=false", "checkout", "-q", "--detach", REV, cwd=src)
    return src


def checkout(work, remote):
    src = fetch(work, remote)
    fixture = ROOT / "Silmaril/Logic/Lem/Surface/Fixtures/let_rec.lem"
    if fixture.read_bytes() != (src / "tests/backends/let_rec.lem").read_bytes():
        raise SystemExit("recursive fixture differs from the pinned source")
    shutil.copy(HERE / "reference.ml", src / "src")
    run("ocamlbuild", "-use-ocamlfind", "-pkg", "yojson", "reference.native", cwd=src / "src")
    return src


def compare(exe, group, accepted):
    files = [path for path, _ in group]
    # Trace the unmodified ocamlyacc parser on accepted inputs only.
    env = dict(os.environ, OCAMLRUNPARAM="p" if accepted else "")
    with tempfile.TemporaryFile() as trace:
        rows = run(exe, *files, env=env, stderr=trace).splitlines()
        trace.seek(0)
        hits = {int(m[1]) for line in trace if (m := re.search(rb"reduce by rule (\d+)", line))}
    count = 0
    for (path, lean), row in zip(group, rows, strict=True):
        ocaml = json.loads(row)
        if (ocaml is not None) != accepted or (lean is not None) != accepted:
            raise SystemExit(f"unexpected acceptance result for {path}")
        if accepted:
            if len(ocaml) != len(lean):
                raise SystemExit(f"declaration count differs for {path}")
            for i, (a, b) in enumerate(zip(ocaml, lean)):
                if a != b:
                    raise SystemExit(f"AST differs for {path} at declaration {i + 1}")
            count += len(ocaml)
    return count, hits - {377}  # synthetic parser entry


def type_errors(src, work):
    # Reproduce tests/type_errors/tester.ml's input_line, Str.split and prelude.
    data = (src / "tests/type_errors/tests").read_bytes()
    if not data.endswith(b"\n"):
        data += b"\n"
    chunks = re.split(rb"^[ \t]*={10,}[ \t]*\n", data, flags=re.M)
    files = []
    for i, chunk in enumerate(filter(None, chunks), 1):
        p = work / f"type-error-{i}.lem"
        p.write_bytes(b"open import Pervasives_extra\n\n" + chunk)
        files.append(p)
    if len(files) != 171:
        raise SystemExit("unexpected type-error suite")
    return files


def check(work, remote):
    src = checkout(work, remote)
    paths = run("git", "ls-files", "*.lem", cwd=src).decode().splitlines()
    if len(paths) != 75 or not REJECTED <= set(paths):
        raise SystemExit("unexpected upstream corpus")
    snippets = type_errors(src, work)
    inputs = [src / p for p in paths] + snippets
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Surface.Tests")
    rows = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", HERE / "Compare.lean", *inputs).splitlines()
    good, bad = json.loads(rows[0])
    samples = []
    for i, sample in enumerate(good + bad):
        p = work / f"sample-{i + 1}.lem"
        p.write_bytes(sample.encode("utf-8"))
        samples.append(p)
    results = dict(zip(samples + inputs, map(json.loads, rows[1:]), strict=True))
    exe = src / "src/reference.native"
    corpus = [(src / p, results[src / p]) for p in paths if p not in REJECTED]
    count, hits = compare(exe, corpus, True)
    compare(exe, [(src / p, results[src / p]) for p in sorted(REJECTED)], False)
    if count != 7213:
        raise SystemExit(f"unexpected upstream declaration count {count}")
    print(f"Upstream corpus: {len(corpus)} ASTs, {len(REJECTED)} rejections, "
          f"{count} top-level declarations, {len(hits)} source productions")
    rejected = snippets[142]  # instance uses the postfix type expression 'a list
    count, _ = compare(exe, [(p, results[p]) for p in snippets if p != rejected], True)
    compare(exe, [(rejected, results[rejected])], False)
    print(f"Upstream type-error suite: {len(snippets)-1} ASTs, 1 rejection, {count} top-level declarations")
    _, extra = compare(exe, [(p, results[p]) for p in samples[:len(good)]], True)
    compare(exe, [(p, results[p]) for p in samples[len(good):]], False)
    print(f"Local cases: {len(good)} ASTs, {len(bad)} rejections")
    hits |= extra
    if hits != REACHABLE:
        raise SystemExit(f"missing rules {sorted(REACHABLE - hits)}, unexpected {sorted(hits - REACHABLE)}")
    print(f"Agreement on all inputs, {len(hits)}/{len(REACHABLE)} reachable source productions")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 tests/lem/check.py [path-to-local-lem-repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), remote)
