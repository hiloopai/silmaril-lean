"""Offline declaration check for Neel Krishnaswami's SC modules at e4af7af9."""

import argparse
from hashlib import sha256
from importlib import import_module
from pathlib import Path

from sound import BASE, PIN, PINS, DEPS, DOC, FWD, HISTORY, PROOFS, ROOT, path, split

previous = import_module("unif-forward.check_source")
run = previous.run
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
NAMES = DOC / "liberal-sound-names.tsv"
DELTA = DOC / "delta-liberal-sound.tsv"
HASHES = {
    NAMES: "13278c4e479d0277aba8d1b25c6f0d3d03b06d4c631635548fd424711b890054",
    DELTA: "d04d48ec7c014aa07a778a70a81fad94e4ddb25efd928aaef2f8ddc86ce03bdd",
    **{p: previous.HASHES[p] for p in HISTORY},
}
SCRIPTS = "0f3afe8f25feb60561bfe67c461ea3495f91d5554b8bedc04036929c002216c1"
EXPORT = "6cd749478f9943b4f354de7c94fa478f1c39f9a933d32d62b3543ba484f604e7"


def digest(data):
    return sha256(data).hexdigest()


def export(directory, mode):
    return run("lake", "env", "lean", "-R", AUDIT.parent, "-DwarningAsError=true",
               "-DautoImplicit=false", "--run", AUDIT, mode, NAMES.resolve(),
               *(p.resolve() for p in HISTORY), cwd=directory)


def compare(opts, files, compiled):
    def git(*args):
        return run("git", "--no-replace-objects", "-C", opts.repo, *args)

    def blob(rev, p):
        return git("cat-file", "blob", f"{rev}:{p}")

    notes = {"notes/concurrent/" + k + ".md" for k in ("README", "lean", "refinement")}
    lean = {path(k) for k in DEPS} | {"lean/SSA/SC.lean"}
    for before, after, expected in zip(PINS, PINS[1:], [notes, lean]):
        headers = git("cat-file", "commit", after).split(b"\n\n", 1)[0].splitlines()
        if [s for s in headers if s.startswith(b"parent ")] != [b"parent " + before.encode()]:
            raise ValueError(f"Unexpected parent of {after}")
        changes = git("diff", "--no-renames", "--name-only", before, after, "--",
                      "lean/*.lean", "notes/concurrent/").decode().splitlines()
        if set(changes) != expected:
            raise ValueError(f"Different Lean or concurrent note paths at {after}")
    rows = ["source_path\t" + "\t".join("sha256_at_" + r[:8] for r in PINS)]
    for p in sorted(lean | notes):
        hs = [digest(blob(r, p)) if git("ls-tree", r, "--", p) else "-" for r in PINS]
        rows.append("\t".join([p, *hs]))
    if DELTA.read_bytes() != ("\n".join(rows) + "\n").encode():
        raise ValueError("Different Git delta")

    inputs = {s: blob(PIN, path(s)).decode() for s in DEPS}
    generated, names = split(inputs, blob(BASE, path(FWD)).decode())
    if files != generated or NAMES.read_bytes() != names:
        raise ValueError("Different split modules or name table")
    print(f"Regenerated {len(files)} modules and the name table.")
    directory = opts.lean_dir or opts.repo / "lean"
    previous.check_build(directory, blob, PIN, inputs)
    original = export(directory, "source")
    if original != compiled:
        for x, y in zip(original.splitlines(), compiled.splitlines()):
            if x != y:
                raise ValueError(f"Different compiler export at {y.split(b',', 1)[0].decode()}")
        raise ValueError("Different number of exported declarations")
    print("The original compiler export matches both public orders.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local ssa-v2 Git store")
    parser.add_argument("--lean-dir", type=Path, help="built e4af7af9 project, defaults to REPO/lean")
    opts = parser.parse_args()
    if opts.lean_dir and not opts.repo:
        parser.error("Source comparison requires the local Git store")
    for p, expected in HASHES.items():
        if digest(p.read_bytes()) != expected:
            raise ValueError(f"Different table: {p}")
    trees = [Path(m.replace(".", "/")) / "Thread" for m in (ROOT, PROOFS)]
    files = {p: p.read_bytes() for tree in trees for p in tree.rglob("*.lean")}
    lines = "".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files))
    if digest(lines.encode()) != SCRIPTS:
        raise ValueError("Different split modules")
    compiled = export(".", "port")
    if digest(compiled) != EXPORT or export(".", "reverse") != compiled:
        raise ValueError("Different declarations or import order")
    print("Checked 139 records, 5 match auxiliaries and 54 proof references in both public orders.")
    if opts.repo:
        compare(opts, files, compiled)


if __name__ == "__main__":
    main()
