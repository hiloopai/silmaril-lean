"""Verify Neel Krishnaswami's 6807f849 port using local Git and Lean inputs."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from port import BASE, MID, PIN, DOC, HISTORY, INDIRECT, PROOFS, ROOT, VERSION
from port import cmds, intermediate, inventory, path, split, table

AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = DOC / "delta-liberal-join.tsv"
NAMES = DOC / "liberal-join-names.tsv"
MID_NAMES = DOC / "liberal-join-dd41cec8-names.tsv"
HASHES = {
    MID_NAMES: "ca99cf2f9fb5ce0dea8e2a02a4dca9fc725b85c3f4d1179a2647c57c03d7ca95",
    DELTA: "33640db71587c47e71eb1996807227829eb7c505c02672a4cabd52cad1f7d6ad",
    NAMES: "1976c4a3539b32b5c1f8310b428253a3703c13214d9644c51a1e3d65890807fa",
    HISTORY[0]: "689e253bfc9074f3c1a509bea40be09792da87b339bbcc7617a34f906cfefd0b",
    HISTORY[1]: "73354f7d19f85364889fb549f1fa6023573602fb859adc3ce99eeed91df529e3",
}
SCRIPTS = "c11839dbc5fff8403a3fb9cd4f399013310fba566e2991cc10838fafb400e14d"
EXPORT = "742f9a67a78bf745bf494a695d6ae5c444c89b921356f582c2b00e4ce079007e"
MIDDLE = "c956538aee9a1bd9ea0fcf3e27339b7847b339b0cc4412e295f3a32f1438cbf8"
POSITIONED = "5da0d096992af95575a0127804598e01aaf09433a7e5c4a0372ae9db82290bc2"
OFFLINE = dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1")


def run(*args, cwd="."):
    return subprocess.check_output(args, cwd=cwd, env=OFFLINE)


def digest(data):
    return sha256(data).hexdigest()


def export(directory, mode, names=NAMES):
    return run("lake", "env", "lean", "-R", AUDIT.parent, "-DwarningAsError=true",
               "-DautoImplicit=false", "--run", AUDIT, mode, names.resolve(),
               *(p.resolve() for p in HISTORY), cwd=directory)


def check_build(directory, blob, rev, inputs):
    todo = [path(s) for s in inputs] + ["lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]
    seen = set()
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        data = blob(rev, p)
        if data != (directory / p.removeprefix("lean/")).read_bytes():
            raise ValueError(f"Different build input at {rev[:8]}: {p}")
        for m in re.findall(r"^import (SSA\.[\w.]+)", data.decode(), re.M):
            todo.append("lean/" + m.replace(".", "/") + ".lean")
    manifest = json.loads((directory / "lake-manifest.json").read_bytes())
    for pkg in manifest["packages"]:
        location = directory / ".lake" / "packages" / pkg["name"]
        if run("git", "-C", location, "rev-parse", "HEAD").decode().strip() != pkg["rev"]:
            raise ValueError(f"Wrong dependency revision: {pkg['name']}")
    if b"version 4.34.0," not in run("lake", "env", "lean", "--version", cwd=directory):
        raise ValueError("Wrong source compiler")
    print(f"Checked {len(seen)} source build inputs at {rev[:8]}.")


def compare(opts, files, compiled, positioned):
    def git(*args):
        return run("git", "--no-replace-objects", "-C", opts.repo, *args)

    def blob(rev, p):
        return git("cat-file", "blob", f"{rev}:{p}")

    def changes(a, b):
        return set(git("diff", "--no-renames", "--name-only", a, b).decode().splitlines())

    left, right = changes(BASE, MID), changes(MID, PIN)
    if (len(left), len(right)) != (20, 25) or left | right != changes(BASE, PIN):
        raise ValueError("Unexpected intermediate path delta")
    rows = ["source_path\tsha256_at_2e3b0cdc\tsha256_at_dd41cec8\tsha256_at_6807f849"]
    for p in sorted(left | right):
        hashes = [digest(blob(rev, p)) if git("ls-tree", rev, "--", p) else "-"
                  for rev in (BASE, MID, PIN)]
        rows.append("\t".join([p, *hashes]))
    if DELTA.read_bytes() != ("\n".join(rows) + "\n").encode():
        raise ValueError("Wrong Git delta")

    topics = {Path(p).stem for p in left | right if p.startswith(("lean/SSA/SC/", "lean/SSA/Generic/"))}
    topics |= INDIRECT
    inputs = {s: blob(PIN, path(s)).decode() for s in topics}
    private = sum(k.startswith("private ") for text in inputs.values() for _, k, *_ in cmds(text))
    regenerated, names = split(inputs)
    if private != 363 or files != regenerated or names != NAMES.read_bytes():
        raise ValueError("Wrong split modules, private helpers or name table")
    shared = {n for _, n, t, _ in inventory(inputs) if not t.startswith(VERSION + ".")}
    for s, text in inputs.items():
        retained = {n: body for n, _, _, _, body in cmds(text) if n in shared}
        if retained:
            old = {n: body for n, _, _, _, body in cmds(blob(BASE, path(s)).decode()) if n in shared}
            if old != retained:
                raise ValueError(f"Changed script for a retained name in {s}")
    print(f"Regenerated {len(files)} modules and the name table. Checked {len(shared)} retained scripts.")

    final = opts.lean_dir or opts.repo / "lean"
    check_build(final, blob, PIN, inputs)
    if export(final, "source") != compiled:
        raise ValueError("Different compiler exports at 6807f849")

    mid = {s: blob(MID, path(s)).decode() for s in topics if git("ls-tree", MID, "--", path(s))}
    check_build(opts.mid_lean_dir, blob, MID, mid)
    rows = inventory(mid)
    mid_names = table(intermediate(rows))
    if mid_names != MID_NAMES.read_bytes() or export(opts.mid_lean_dir, "mid", MID_NAMES) != positioned:
        raise ValueError("Different compiler exports at dd41cec8")
    with TemporaryDirectory() as temp:
        common = Path(temp) / "mid.tsv"
        common.write_bytes(table(rows))
        exported = export(opts.mid_lean_dir, "mid", common)
    if digest(exported) != MIDDLE:
        raise ValueError("Different compiler export at dd41cec8")
    # Both source exports use the same spelling for corresponding constants.
    before, after = (dict(map(json.loads, data.splitlines())) for data in (exported, compiled))
    changed = {n for n in before if before[n] != after.get(n)}
    if (before.keys() - after.keys() or len(after.keys() - before.keys()) != 78 or
            len(changed) != 48 or any(not n.startswith("SSA.SC.Pool.BackInv.") for n in changed)):
        raise ValueError("Different intermediate declarations")
    print("Compared both source exports. All 48 changed records are under BackInv. No name disappeared.")

    if opts.output:
        opts.output.mkdir(parents=True, exist_ok=False)
        for p, data in {**regenerated, NAMES: names, MID_NAMES: mid_names}.items():
            target = opts.output / p
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with the three pins")
    parser.add_argument("--lean-dir", type=Path, help="built 6807f849 project, defaults to REPO/lean")
    parser.add_argument("--mid-lean-dir", type=Path, help="built dd41cec8 project")
    parser.add_argument("--output", type=Path, help="save verified regeneration to a new directory")
    opts = parser.parse_args()
    if not opts.repo and (opts.mid_lean_dir or opts.lean_dir or opts.output):
        parser.error("Source options require a Git store")
    if opts.repo and not opts.mid_lean_dir:
        parser.error("Direct comparison requires --mid-lean-dir")
    for p, expected in HASHES.items():
        if digest(p.read_bytes()) != expected:
            raise ValueError(f"Different table: {p}")
    paths = (Path(m.replace(".", "/")) / area for m in (ROOT, PROOFS) for area in ("Run", "Thread"))
    files = {p: p.read_bytes() for tree in paths for p in tree.rglob("*.lean")}
    lines = "".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files))
    if digest(lines.encode()) != SCRIPTS:
        raise ValueError("Different split modules")
    compiled = export(".", "port")
    if digest(compiled) != EXPORT or export(".", "reverse") != compiled:
        raise ValueError("Different declarations or order-dependent import")
    print("Checked 367 signatures, 15 auxiliaries and 184 proof references in both orders.")
    positioned = export(".", "mid-port", MID_NAMES)
    if digest(positioned) != POSITIONED or export(".", "mid-reverse", MID_NAMES) != positioned:
        raise ValueError("Different intermediate declarations or order-dependent import")
    print("Checked 289 intermediate signatures and 15 auxiliaries in both orders.")
    if opts.repo:
        compare(opts, files, compiled, positioned)


if __name__ == "__main__":
    main()
