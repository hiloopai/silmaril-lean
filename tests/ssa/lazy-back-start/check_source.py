"""Check Neel Krishnaswami's SC entry proofs at 2e3b0cdc using local inputs."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from port import BASE, DEP, DOC, PIN, PROOFS, ROOT, cmds, split

AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = DOC / "delta-pool-lazy-back-start.tsv"
NAMES = DOC / "pool-lazy-back-start-names.tsv"
HISTORY = DOC / "pool-lazy-back-ok-names.tsv"
HASHES = {
    DELTA: "2923c50e7e7022d8368eb46bd215396a8753ec05ebff746c6995f0dc1e12abf1",
    NAMES: "73354f7d19f85364889fb549f1fa6023573602fb859adc3ce99eeed91df529e3",
    HISTORY: "689e253bfc9074f3c1a509bea40be09792da87b339bbcc7617a34f906cfefd0b",
}
SCRIPTS = "5c38831811c766cd127e32cdc6ee645f4e9281df9133cbacd810de589ee2e08e"
EXPORT = "fd2d0ffbcef2d3d00ff7f9b601996c25e668494e1417789fd056e5867b0eb474"
OFFLINE = dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1")


def run(*args, cwd="."):
    return subprocess.check_output(args, cwd=cwd, env=OFFLINE)


def digest(data):
    return sha256(data).hexdigest()


def export(directory, mode):
    return run("lake", "env", "lean", "-R", AUDIT.parent, "-DwarningAsError=true",
               "-DautoImplicit=false", "--run", AUDIT, mode, NAMES.resolve(), HISTORY.resolve(),
               cwd=directory)


def compare(repo, directory, files, compiled, output):
    def git(*args):
        return run("git", "--no-replace-objects", "-C", repo, *args)

    def blob(rev, path):
        return git("cat-file", "blob", f"{rev}:{path}")

    rows = ["source_path\tsha256_at_292a0645\tsha256_at_2e3b0cdc"]
    changed = set()
    for line in git("diff", "--no-renames", "--name-status", BASE, PIN).decode().splitlines():
        status, path = line.split("\t")
        changed.add(path)
        before = "-" if status == "A" else digest(blob(BASE, path))
        rows.append("\t".join([path, before, digest(blob(PIN, path))]))
    if DELTA.read_bytes() != ("\n".join(rows) + "\n").encode():
        raise ValueError("Wrong Git delta")

    topics = {f"lean/SSA/SC/Thread/{stem}.lean" for stem in DEP}
    inputs = {Path(p).stem: blob(PIN, p).decode() for p in topics}
    private = sum(kind.startswith("private ") for s in inputs.values() for _, kind, *_ in cmds(s))
    regenerated, names = split(inputs)
    if private != 22 or files != regenerated or names != NAMES.read_bytes():
        raise ValueError("Different split modules, private helpers or name map")

    todo = list(topics) + ["lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]
    seen = set()
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        text = blob(PIN, p)
        if text != (directory / p.removeprefix("lean/")).read_bytes():
            raise ValueError(f"Wrong source build input: {p}")
        for m in re.findall(r"^import (SSA\.[\w.]+)", text.decode(), re.M):
            todo.append("lean/" + m.replace(".", "/") + ".lean")
    if changed & seen != topics:
        raise ValueError("Different changed imports")
    manifest = json.loads((directory / "lake-manifest.json").read_bytes())
    for pkg in manifest["packages"]:
        location = directory / ".lake" / "packages" / pkg["name"]
        if run("git", "-C", location, "rev-parse", "HEAD").decode().strip() != pkg["rev"]:
            raise ValueError(f"Wrong dependency revision: {pkg['name']}")
    if b"version 4.34.0," not in run("lake", "env", "lean", "--version", cwd=directory):
        raise ValueError("Wrong source compiler")
    if export(directory, "source") != compiled:
        raise ValueError("Different compiler exports")
    print(f"Verified {len(changed)} paths, {len(seen)} build inputs and the Lean 4.34.0 export.")
    print(f"Regenerated {len(files)} files and the name map with {private} private helpers.")
    if output:
        output.mkdir(parents=True, exist_ok=False)
        for p, data in {**regenerated, NAMES: names}.items():
            target = output / p
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with both source revisions")
    parser.add_argument("--lean-dir", type=Path, help="built author project, defaults to REPO/lean")
    parser.add_argument("--output", type=Path, help="save verified regeneration to a new directory")
    opts = parser.parse_args()
    if (opts.lean_dir or opts.output) and not opts.repo:
        parser.error("--lean-dir and --output require a local Git store")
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
    print("Checked 66 signatures, generated eliminators and six proof references in both orders.")
    if opts.repo:
        compare(opts.repo, opts.lean_dir or opts.repo / "lean", files, compiled, opts.output)


if __name__ == "__main__":
    main()
