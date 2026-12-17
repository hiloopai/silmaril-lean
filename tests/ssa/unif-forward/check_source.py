"""Verify Neel Krishnaswami's c314fd3e port using local Git and Lean inputs."""

import argparse
from hashlib import sha256
from importlib import import_module
import os
from pathlib import Path
import subprocess

from forward import BASE, MID, NOTE, PIN, DEPS, DOC, HISTORY, PROOFS, ROOT, cmds, path, split

check_build = import_module("liberal-join.check_source").check_build

AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = DOC / "delta-unif-forward.tsv"
NAMES = DOC / "unif-forward-names.tsv"
HASHES = {
    DELTA: "76eb042b464fb0f4b55458fb35691ea99508df176fe9780fa0eeef155d1428dc",
    NAMES: "c6a3d4fcff534aa3947249fb67d0a38d94ce089036a16e5b5388641ea9944e4a",
    HISTORY[0]: "689e253bfc9074f3c1a509bea40be09792da87b339bbcc7617a34f906cfefd0b",
    HISTORY[1]: "73354f7d19f85364889fb549f1fa6023573602fb859adc3ce99eeed91df529e3",
    HISTORY[2]: "1976c4a3539b32b5c1f8310b428253a3703c13214d9644c51a1e3d65890807fa",
    HISTORY[3]: "c1da465a21daaf7d28382a5055c4789e41b13219237ba628e03d11258df24344",
}
SCRIPTS = "f9faa7e2c14a09d927de155668d8999a7c68dff822fe05e24362064dbbc9bd51"
EXPORT = "bad3b7885c7a021cc1128e89c2af0b4d766b190b3d51bb01a6b6ab4ee2fc017b"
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
        return set(git("diff", "--no-renames", "--name-only", a, b, "--",
                       "lean/", "notes/concurrent/").decode().splitlines())

    topics = {path(k) for k in DEPS}
    entry = {"lean/SSA/SC.lean", "lean/LAYOUT.md"}
    note = {"notes/concurrent/refinement.md"}
    last = {path("PoolLazyPreKeep")}
    if (changes(BASE, MID) != (topics - last) | entry | note
            or changes(MID, NOTE) != note or changes(NOTE, PIN) != entry | last):
        raise ValueError("Unexpected Lean or concurrent notes delta")
    pins = [BASE, MID, NOTE, PIN]
    rows = ["source_path\t" + "\t".join("sha256_at_" + r[:8] for r in pins)]
    for p in sorted(topics | entry | note):
        hs = [digest(blob(r, p)) if git("ls-tree", r, "--", p) else "-" for r in pins]
        rows.append("\t".join([p, *hs]))
    if DELTA.read_bytes() != ("\n".join(rows) + "\n").encode():
        raise ValueError("Wrong Git delta")

    inputs = {s: blob(PIN, path(s)).decode() for s in DEPS}
    private = sum(k.startswith("private ") for text in inputs.values() for _, k, *_ in cmds(text))
    regenerated, names = split(inputs)
    if private != 22 or files != regenerated or names != NAMES.read_bytes():
        raise ValueError("Wrong split modules, private helpers or name table")
    print(f"Regenerated {len(files)} modules and the name table, including {private} private proofs.")

    final = opts.lean_dir or opts.repo / "lean"
    check_build(final, blob, PIN, inputs)
    if export(final, "source") != compiled:
        raise ValueError("Different compiler exports at c314fd3e")

    print("The pinned compiler export matches both import orders.")

    if opts.output:
        opts.output.mkdir(parents=True, exist_ok=False)
        for p, data in {**regenerated, NAMES: names}.items():
            target = opts.output / p
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with the four pinned revisions")
    parser.add_argument("--lean-dir", type=Path, help="built c314fd3e project, defaults to REPO/lean")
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
    print("Checked 113 signatures, 6 auxiliaries and 18 proof references in both orders.")
    if opts.repo:
        compare(opts, files, compiled)


if __name__ == "__main__":
    main()
