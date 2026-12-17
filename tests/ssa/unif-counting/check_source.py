"""Verify Neel Krishnaswami's 710257e1 port using local Git and Lean inputs."""

import argparse
from hashlib import sha256
from importlib import import_module
import os
from pathlib import Path
import subprocess

from counting import BASE, PIN, DOC, HISTORY, PROOFS, ROOT, VERSION, cmds, inventory, path, split

check_build = import_module("liberal-join.check_source").check_build

AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = DOC / "delta-unif-counting.tsv"
NAMES = DOC / "unif-counting-names.tsv"
HASHES = {
    DELTA: "76d88555286d19841bcd13d7e552824f1d96340f0c6e410bed5644a6069f7ac0",
    NAMES: "c1da465a21daaf7d28382a5055c4789e41b13219237ba628e03d11258df24344",
    HISTORY[0]: "689e253bfc9074f3c1a509bea40be09792da87b339bbcc7617a34f906cfefd0b",
    HISTORY[1]: "73354f7d19f85364889fb549f1fa6023573602fb859adc3ce99eeed91df529e3",
    HISTORY[2]: "1976c4a3539b32b5c1f8310b428253a3703c13214d9644c51a1e3d65890807fa",
}
SCRIPTS = "6ab344766f12e1dd2dc410fbf0660e2a97a78f31a3b84107d2df54eefd28a46e"
EXPORT = "dad15d23927835f4db47c7d09585d98c92fcd563faf31e10b956f9b783ca745a"
OFFLINE = dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1")


def run(*args, cwd="."):
    return subprocess.check_output(args, cwd=cwd, env=OFFLINE)


def digest(data):
    return sha256(data).hexdigest()


def export(directory, mode, names=NAMES):
    return run("lake", "env", "lean", "-R", AUDIT.parent, "-DwarningAsError=true",
               "-DautoImplicit=false", "--run", AUDIT, mode, names.resolve(),
               *(p.resolve() for p in HISTORY), cwd=directory)


def compare(opts, files, compiled):
    def git(*args):
        return run("git", "--no-replace-objects", "-C", opts.repo, *args)

    def blob(rev, p):
        return git("cat-file", "blob", f"{rev}:{p}")

    def changes(a, b):
        return set(git("diff", "--no-renames", "--name-only", a, b).decode().splitlines())

    delta = changes(BASE, PIN)
    if len(delta) != 31:
        raise ValueError("Unexpected path delta")
    rows = ["source_path\tsha256_at_6807f849\tsha256_at_710257e1"]
    for p in sorted(delta):
        rows.append("\t".join([p, digest(blob(BASE, p)), digest(blob(PIN, p))]))
    if DELTA.read_bytes() != ("\n".join(rows) + "\n").encode():
        raise ValueError("Wrong Git delta")

    topics = {Path(p).stem for p in delta if p.startswith("lean/SSA/SC/Thread/")}
    inputs = {s: blob(PIN, path(s)).decode() for s in topics}
    private = sum(k.startswith("private ") for text in inputs.values() for _, k, *_ in cmds(text))
    regenerated, names = split(inputs)
    if private != 376 or files != regenerated or names != NAMES.read_bytes():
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
        raise ValueError("Different compiler exports at 710257e1")

    print("The pinned compiler export matches both import orders.")

    if opts.output:
        opts.output.mkdir(parents=True, exist_ok=False)
        for p, data in {**regenerated, NAMES: names}.items():
            target = opts.output / p
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with both pins")
    parser.add_argument("--lean-dir", type=Path, help="built 710257e1 project, defaults to REPO/lean")
    parser.add_argument("--output", type=Path, help="save verified regeneration to a new directory")
    opts = parser.parse_args()
    if not opts.repo and (opts.lean_dir or opts.output):
        parser.error("Source options require a Git store")
    for p, expected in HASHES.items():
        if digest(p.read_bytes()) != expected:
            raise ValueError(f"Different table: {p}")
    paths = (Path(m.replace(".", "/")) / "Thread" for m in (ROOT, PROOFS))
    files = {p: p.read_bytes() for tree in paths for p in tree.rglob("*.lean")}
    lines = "".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files))
    if digest(lines.encode()) != SCRIPTS:
        raise ValueError("Different split modules")
    compiled = export(".", "port")
    if digest(compiled) != EXPORT or export(".", "reverse") != compiled:
        raise ValueError("Different declarations or order-dependent import")
    print("Checked 298 signatures, 15 auxiliaries and 56 proof references in both orders.")
    if opts.repo:
        compare(opts, files, compiled)


if __name__ == "__main__":
    main()
