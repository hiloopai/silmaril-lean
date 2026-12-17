"""Verify Neel Krishnaswami's SC forward and S4 ports using local Git and Lean inputs."""

import argparse
from hashlib import sha256
from importlib import import_module
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from s4 import PIN, LABEL, PINS, FWD, DEPS, DOC, HISTORY, PROOFS, ROOT, path, split

prior = import_module("unif-forward.check_source")

AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = DOC / "delta-forward-s4.tsv"
EARLY = DOC / "forward-s4-names.tsv"
NAMES = DOC / "forward-s4-85664de6-names.tsv"
HASHES = {
    **{p: prior.HASHES[p] for p in HISTORY[:-1]},
    HISTORY[-1]: "13278c4e479d0277aba8d1b25c6f0d3d03b06d4c631635548fd424711b890054",
    EARLY: "4f0c3fe88699a05c87292f920a45be09a691ec9c7926e525ad94e61cd4cbcb46",
    NAMES: "d80f6e81eb293834745107c15cc5290755aa818afed9ca09921a59c1dcd32542",
    DELTA: "15dab4d2a2bb4ff273348d81bcd7b8d5bc1de73452b41324aa389edc256024c4",
}
SCRIPTS = "be3d72eebb373bc620f2d956f1c1286425b31bb15d20c58af9adf39b26fcf743"
EXPORT = "420f8416c54f7152e9c56e776897fd8b611b77bd27fa789650be3da5cce7b78c"
FIRST_EXPORT = "01b582e4f795ad2116254b797fd23b21aacceec5e93c823650ff142f1e476f89"
OFFLINE = dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1")


def run(*args, cwd="."):
    return subprocess.check_output(args, cwd=cwd, env=OFFLINE)


def digest(data):
    return sha256(data).hexdigest()


def export(directory, mode, names=NAMES, *, driver=AUDIT, history=HISTORY):
    # Build the shared exporter with the selected project's own Lean.
    with TemporaryDirectory() as tmp:
        lean = ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false"]
        run(*lean, "-R", AUDIT.parent, "-o", Path(tmp) / "ForwardAudit.olean",
            AUDIT.with_name("ForwardAudit.lean"), cwd=directory)
        return subprocess.check_output(
            [*lean, "-R", driver.parent, "--run", driver, mode, names.resolve(),
             *(p.resolve() for p in history)], env=dict(OFFLINE, LEAN_PATH=tmp), cwd=directory)


def compare(opts, files, compiled):
    def git(*args):
        return run("git", "--no-replace-objects", "-C", opts.repo, *args)

    def blob(rev, p):
        return git("cat-file", "blob", f"{rev}:{p}")

    scoped = {path(k) for k in DEPS} | {"lean/SSA/SC.lean", "lean/LAYOUT.md",
        "notes/concurrent/README.md", "notes/concurrent/lean.md", "notes/concurrent/refinement.md"}
    changed = git("diff", "--no-renames", "--name-only", PINS[0], LABEL, "--",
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

    first = {s: blob(PIN, path(s)).decode() for s in DEPS}
    latest = {s: blob(LABEL, path(s)).decode() for s in DEPS}
    if any(first[k] != latest[k] for k in DEPS if k != FWD):
        raise ValueError("Unexpected script changes outside PoolLazyFwd")
    previous = blob(PINS[0], path(FWD)).decode()
    regenerated, old, names = split(first, previous, latest[FWD])
    if files != regenerated or names != NAMES.read_bytes() or old != EARLY.read_bytes():
        raise ValueError("Wrong split modules or name tables")
    print(f"Regenerated {len(files)} modules and both tables.")

    last = opts.lean_dir or opts.repo / "lean"
    for directory, pin, table in [(opts.first_dir, PIN, EARLY), (last, LABEL, NAMES)]:
        prior.check_build(directory, blob, pin, DEPS)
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
    parser.add_argument("--first-dir", type=Path, help="built 79f482db project")
    parser.add_argument("--lean-dir", type=Path, help="built 85664de6 project, defaults to REPO/lean")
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
             for area in ("Thread", "Labelled"))
    files = {p: p.read_bytes() for tree in paths for p in tree.rglob("*.lean")}
    lines = "".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files))
    if digest(lines.encode()) != SCRIPTS:
        raise ValueError("Different split modules")
    compiled = {}
    for table, expected in [(NAMES, EXPORT), (EARLY, FIRST_EXPORT)]:
        compiled[table] = export(".", "port", table)
        if digest(compiled[table]) != expected or export(".", "reverse", table) != compiled[table]:
            raise ValueError(f"Different declarations or order-dependent import in {table}")
    print("Checked 89 and 94 signatures, 8 auxiliaries and 2 proof references.")
    if opts.repo:
        compare(opts, files, compiled)


if __name__ == "__main__":
    main()
