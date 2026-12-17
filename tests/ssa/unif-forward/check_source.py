"""Verify Neel Krishnaswami's c314fd3e port using local Git and Lean inputs."""

import argparse
from hashlib import sha256
from importlib import import_module
import os
from pathlib import Path
import subprocess

from forward import FIRST, PIN, PINS, FWD, DEPS, DOC, HISTORY, PROOFS, ROOT, cmds, path, split

check_build = import_module("liberal-join.check_source").check_build

AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = DOC / "delta-unif-forward.tsv"
NAMES = DOC / "unif-forward-names.tsv"
EARLY = DOC / "unif-forward-9a240ab8-names.tsv"
HASHES = {
    EARLY: "2f1bd0b04c783c40a38f85830d19b1bc94bb75019b6f4522e5b3b762dc18c6f7",
    DELTA: "2a3d0ef0d52a6f6f9043ad8732cad5cb5e14412942dc90d2c3d09f48c504377f",
    NAMES: "c6a3d4fcff534aa3947249fb67d0a38d94ce089036a16e5b5388641ea9944e4a",
    HISTORY[0]: "689e253bfc9074f3c1a509bea40be09792da87b339bbcc7617a34f906cfefd0b",
    HISTORY[1]: "73354f7d19f85364889fb549f1fa6023573602fb859adc3ce99eeed91df529e3",
    HISTORY[2]: "1976c4a3539b32b5c1f8310b428253a3703c13214d9644c51a1e3d65890807fa",
    HISTORY[3]: "c1da465a21daaf7d28382a5055c4789e41b13219237ba628e03d11258df24344",
}
SCRIPTS = "24cbdc9f4d51624d2506c96b9dbcc47151013b42812039fa9db4ef30276cc523"
EXPORT = "bad3b7885c7a021cc1128e89c2af0b4d766b190b3d51bb01a6b6ab4ee2fc017b"
FIRST_EXPORT = "525c6c867214535714eacc3e6cd506780fcb89dc10ae8a9e55d330dec035d082"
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

    scoped = {path(k) for k in DEPS} | {"lean/SSA/SC.lean", "lean/LAYOUT.md",
                                             "notes/concurrent/refinement.md"}
    changed = git("diff", "--no-renames", "--name-only", PINS[0], PIN, "--",
                  "lean/", "notes/concurrent/").decode().splitlines()
    if set(changed) != scoped:
        raise ValueError("Unexpected Lean or concurrent notes delta")
    for before, after in zip(PINS, PINS[1:]):
        commit = git("cat-file", "commit", after).split(b"\n\n", 1)[0].splitlines()
        if [s for s in commit if s.startswith(b"parent ")] != [b"parent " + before.encode()]:
            raise ValueError(f"Unexpected parent of {after}")
    rows = ["source_path\t" + "\t".join("sha256_at_" + r[:8] for r in PINS)]
    for p in sorted(scoped):
        hs = [digest(blob(r, p)) if git("ls-tree", r, "--", p) else "-" for r in PINS]
        rows.append("\t".join([p, *hs]))
    if DELTA.read_bytes() != ("\n".join(rows) + "\n").encode():
        raise ValueError("Wrong Git delta")

    inputs = {s: blob(PIN, path(s)).decode() for s in DEPS}
    first = {s: blob(FIRST, path(s)).decode() for s in (FWD, "PoolSidesPE")}
    if first["PoolSidesPE"] != inputs["PoolSidesPE"]:
        raise ValueError("Different side predicates between editions")
    private = sum(k.startswith("private ") for text in inputs.values() for _, k, *_ in cmds(text))
    regenerated, names, old = split(inputs, first[FWD])
    if (private != 22 or files != regenerated or names != NAMES.read_bytes()
            or old != EARLY.read_bytes()):
        raise ValueError("Wrong split modules, private helpers or name tables")
    print(f"Regenerated {len(files)} modules and both tables, including {private} private proofs.")

    final = opts.lean_dir or opts.repo / "lean"
    for directory, pin, stems, table in [(opts.first_dir, FIRST, first, EARLY),
                                          (final, PIN, inputs, NAMES)]:
        check_build(directory, blob, pin, stems)
        if export(directory, "source", table) != compiled[table]:
            raise ValueError(f"Different compiler exports at {pin}")
    print("Both pinned compiler exports match both import orders.")

    if opts.output:
        opts.output.mkdir(parents=True, exist_ok=False)
        for p, data in {**regenerated, NAMES: names, EARLY: old}.items():
            target = opts.output / p
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with the pinned revision interval")
    parser.add_argument("--first-dir", type=Path, help="built 9a240ab8 project")
    parser.add_argument("--lean-dir", type=Path, help="built c314fd3e project, defaults to REPO/lean")
    parser.add_argument("--output", type=Path, help="save verified regeneration to a new directory")
    opts = parser.parse_args()
    if opts.repo and not opts.first_dir:
        parser.error("Direct comparison requires --first-dir")
    if not opts.repo and (opts.first_dir or opts.lean_dir or opts.output):
        parser.error("Source options require a Git store")
    for p, expected in HASHES.items():
        if digest(p.read_bytes()) != expected:
            raise ValueError(f"Different table: {p}")
    paths = (Path(m.replace(".", "/")) / area for m in (ROOT, PROOFS)
             for area in ("Thread", "Historical"))
    files = {p: p.read_bytes() for tree in paths for p in tree.rglob("*.lean")}
    lines = "".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files))
    if digest(lines.encode()) != SCRIPTS:
        raise ValueError("Different split modules")
    compiled = {}
    for table, expected in [(NAMES, EXPORT), (EARLY, FIRST_EXPORT)]:
        compiled[table] = export(".", "port", table)
        if digest(compiled[table]) != expected or export(".", "reverse", table) != compiled[table]:
            raise ValueError(f"Different declarations or order-dependent import in {table}")
    print("Checked 113 current and 86 historical signatures, 6 auxiliaries and 18 proof references.")
    if opts.repo:
        compare(opts, files, compiled)


if __name__ == "__main__":
    main()
