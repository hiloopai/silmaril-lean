"""Check Neel Krishnaswami's 292a0645 SC port, optionally against both local source pins."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from generate import BASE, DOC, PIN, PR, ROOT, VER, cmds, generate, historical, name_table

DELTA = DOC / "delta-pool-lazy-back-ok.tsv"
NAMES = DOC / "pool-lazy-back-ok-names.tsv"
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
INDIRECT = {"PoolLazyBackHeap", "PoolLazyBackLem", "PoolLazyProph"}
THREAD = "lean/SSA/SC/Thread/"
OFFLINE = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="")
EXPORT = "06770c8216fbc33a02c48c47e2d61b37cbcc50c41d6e27c63f184f6e7f37ae84"
SCRIPTS = "edfb6518a177d2b74fc7b391ac64f6e569ed7279584d5f551aeada799cafe29a"


def digest(data):
    return sha256(data).hexdigest()


def port_files():
    paths = (Path(m.replace(".", "/")) / "Thread" for m in (ROOT, PR))
    return {p: p.read_bytes() for root in paths for p in root.rglob("*.lean")}


def fingerprint(files):
    return digest("".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files)).encode())


def export(directory, mode):
    return subprocess.check_output(
        ["lake", "env", "lean", "-R", AUDIT.parent, "-DwarningAsError=true", "-DautoImplicit=false",
         "--run", AUDIT, mode, NAMES.resolve()], cwd=directory, env=OFFLINE,
    )


def compare(repo, directory, port, compiled, output):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, *args], env=OFFLINE,
        )

    def blob(rev, path):
        return git("cat-file", "blob", f"{rev}:{path}")

    rows = ["source_path\tsha256_at_4648594c\tsha256_at_292a0645"]
    changed = set()
    for line in git("diff", "--no-renames", "--name-status", BASE, PIN).decode().splitlines():
        status, path = line.split("\t")
        changed.add(path)
        before = "-" if status == "A" else digest(blob(BASE, path))
        rows.append("\t".join([path, before, digest(blob(PIN, path))]))
    if DELTA.read_bytes() != ("\n".join(rows) + "\n").encode():
        raise ValueError("Different source delta")
    direct = {p for p in changed if p.startswith(THREAD)}
    files = direct | {f"{THREAD}{n}.lean" for n in INDIRECT}
    inputs = {Path(p).stem: blob(PIN, p).decode() for p in files}
    modules, mapping = generate(inputs)
    rebuilt = {Path(m.replace(".", "/") + ".lean"): s.encode() for m, s in modules.items()}
    names = name_table(inputs, mapping).encode()
    if rebuilt != port or names != NAMES.read_bytes():
        raise ValueError("Regenerated modules or name map differ")

    # Some proofs moved to PoolLazyBackAux. Compare them by name, across files.
    previous = {}
    for stem in {row[0] for row in historical().values()}:
        for n, kind, _, _, body in cmds(blob(BASE, f"{THREAD}{stem}.lean").decode()):
            if not kind.startswith("private "):
                previous[n] = body
    private = retained = 0
    for src in inputs.values():
        for n, kind, _, _, body in cmds(src):
            if kind.startswith("private "):
                private += 1
            elif not mapping[n][1].startswith(VER + "."):
                if previous[n] != body:
                    raise ValueError(f"Changed declaration with an earlier owner: {n}")
                retained += 1
    if (len(files), len(mapping), private, retained) != (24, 186, 561, 101):
        raise ValueError("Incomplete declaration inventory")

    # Verify the actual source build inputs, including unchanged SSA dependencies.
    todo = [f"{THREAD}PoolLazyBackOk.lean", "lean/lean-toolchain",
            "lean/lakefile.toml", "lean/lake-manifest.json"]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        data = blob(PIN, path)
        if (directory / path.removeprefix("lean/")).read_bytes() != data:
            raise ValueError(f"Unexpected source build input: {path}")
        for m in re.findall(r"^import (SSA\.[\w.]+)", data.decode(), re.M):
            todo.append("lean/" + m.replace(".", "/") + ".lean")
    if not files <= seen or changed & seen != direct:
        raise ValueError("Different changed source imports")
    manifest = json.loads((directory / "lake-manifest.json").read_bytes())
    for pkg in manifest["packages"]:
        location = directory / ".lake" / "packages" / pkg["name"]
        head = subprocess.check_output(["git", "-C", location, "rev-parse", "HEAD"], env=OFFLINE)
        if head.decode().strip() != pkg["rev"]:
            raise ValueError(f"Wrong pinned dependency: {pkg['name']}")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=directory, env=OFFLINE)
    if b"version 4.34.0," not in version or export(directory, "source") != compiled:
        raise ValueError("Different compiler exports across projects")
    print(f"Verified {len(changed)} paths, {len(seen)} source build inputs and the Lean 4.34.0 export.")
    print(f"Regenerated {len(rebuilt)} files and the name map. Verified {retained} retained scripts.")

    if output:
        output.mkdir(parents=True, exist_ok=False)
        for p, data in {**rebuilt, NAMES: names}.items():
            target = output / p
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with the two pins")
    parser.add_argument("--lean-dir", type=Path, help="built author project, defaults to REPO/lean")
    parser.add_argument("--output", type=Path, help="save verified regenerated files in a new directory")
    opts = parser.parse_args()
    if (opts.lean_dir or opts.output) and not opts.repo:
        parser.error("--lean-dir and --output require a local Git store")
    if digest(DELTA.read_bytes()) != "7172ddf59ba024a0f7ba39ccf08c6ade10cb57472d743f4f15cd7f3c00f31aab":
        raise ValueError("Wrong delta manifest")
    if digest(NAMES.read_bytes()) != "689e253bfc9074f3c1a509bea40be09792da87b339bbcc7617a34f906cfefd0b":
        raise ValueError("Wrong name table")
    port = port_files()
    if fingerprint(port) != SCRIPTS:
        raise ValueError("Wrong public or proof module")
    compiled = export(".", "port")
    if digest(compiled) != EXPORT or export(".", "reverse") != compiled:
        raise ValueError("Wrong compiler export or order-dependent declarations")
    print("Verified 330 signatures, 27 helpers and 135 private proof references in both orders.")
    if opts.repo:
        compare(opts.repo, opts.lean_dir or opts.repo / "lean", port, compiled, opts.output)


if __name__ == "__main__":
    main()
