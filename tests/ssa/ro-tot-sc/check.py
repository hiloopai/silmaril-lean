"""Check the SC applications of Neel Krishnaswami's two read-only rules."""

import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import scripts

HERE = Path(__file__).resolve().parent
TESTS = Path("tests/ssa")
DOCS = Path("docs/ssa/ssa-v2")
API = "Silmaril.SSA.KrishnaswamiRoTot.SC."
BASE = "c93ed2c83d55637022dc372f55ffaeef75a74928"
EARLY = "029ee33c7f2a022ced9aab709519aa7b191b8c63"
NOTES = "ba675754dd1c6dc3e9f51a3bf631e4f293175eb4"
LATE = "8d3c3398f1c98f48710238068c37b3059f4703a8"
FINAL = "8f0221eb387cd6d8c28889dfcb8d7a257952d98c"
TYPES = "d924c7aaaac683df407db7745a4736c431bb06f002af4a5035577e45535d0f12"
SCRIPTS = "db7a74d3b0eb271b9e2b08a3007530cdd0fea80b151630a5d38e6576ef3c6551"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(obj):
    return sha256(json.dumps(obj, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def git(root, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", root, *args],
        env=dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1"),
    )


def blob(repo, rev, path):
    return git(repo, "cat-file", "blob", rev + ":" + path)


def manifest(repo, rows):
    paths = {"lean/SSA/SC/" + r["module"].rsplit(".", 1)[0].replace(".", "/") + ".lean" for r in rows}
    direct = set()
    chain = (BASE, EARLY, NOTES, LATE, FINAL)
    for a, b in zip(chain, chain[1:]):
        raw = git(repo, "cat-file", "commit", b).split(b"\n\n", 1)[0]
        require(re.findall(rb"^parent (\w+)$", raw, re.M) == [a.encode()], b)
        changed = git(repo, "diff", "--name-only", a, b).decode().splitlines()
        direct.update(p for p in changed if p.startswith(("lean/SSA/SC/Conc/", "lean/SSA/SC/Std/")))
    require(direct <= paths, f"Unmapped changed SC file(s) {direct - paths}")
    require(not git(repo, "diff", "--name-only", LATE, FINAL, "--", "lean"), FINAL)
    paths.update("notes/concurrent/" + name + ".md" for name in ("invariant-safety", "syntax", "total-runs"))
    yield "source_path\tchange\tsha256_at_029ee33c\tsha256_at_8f0221eb"
    for p in sorted(paths):
        role = "notes" if p.startswith("notes/") else "direct" if p in direct else "dependent"
        yield "\t".join([p, role, *(sha256(blob(repo, rev, p)).hexdigest() for rev in (EARLY, FINAL))])


def inputs(repo, rev, src):
    todo = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "SSA/SC.lean"]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        data = blob(repo, rev, "lean/" + path)
        require(data == (src / path).read_bytes(), path)
        for name in re.findall(r"^import (SSA\.[\w.]+)", data.decode(), re.M):
            todo.append(name.replace(".", "/") + ".lean")
    print(f"{rev[:8]} matched {len(seen)} build inputs.")


def versions():
    with (HERE / "names.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    old = {r["name"]: r for r in rows if r["pin"] == EARLY[:8]}
    new = {r["name"]: r for r in rows if r["pin"] == LATE[:8]}
    aliases = [n for n in new if new[n]["depends"] == "alias"]
    latest = old.copy()
    for n in aliases:
        del latest[n[:-4]]
    latest.update(new)
    require((len(rows), len(old), len(latest), len(aliases)) == (272, 255, 259, 13), "Invalid inventory")
    return rows, old, latest, aliases


def history():
    """Resolve source names via previously established public owners, in revision order."""
    names = {}
    for stem in ("cumulative", "total-sound", "local-ends", "krishnaswami-total-mode-sc",
                 "krishnaswami-ro-tot-generic"):
        for line in (TESTS / stem / "names.tsv").read_text().splitlines():
            key, value, *_ = line.split("\t")
            names[key] = value
    for path, skip, offset in ((DOCS / "sound-in-names.tsv", 1, 0),
                               (DOCS / "started-total-names.tsv", 1, 2),
                               (TESTS / "krishnaswami-started-sc/names.tsv", 0, 0)):
        for line in path.read_text().splitlines()[skip:]:
            key, value = line.split("\t")[offset:offset + 2]
            names[key] = value
    return names


def rename(n, names):
    if n in names:
        return names[n]
    parent, sep, label = n.rpartition(".")
    return rename(parent, names) + sep + label if sep else label


def restore(node, names):
    """Translate names in compiled expressions, including only Finset unions."""
    if not isinstance(node, list) or not node:
        return
    if node[0] == "app" and node[1][0] == "app" and node[1][1][:2] == ["const", "Union.union"]:
        inst = node[2]
        while inst[0] == "app":
            inst = inst[1]
        if inst[:2] == ["const", "Finset.instUnion"]:
            node[1][1][1], inst[1] = "Max.max", "Finset.instMax"
    if node[0] in ("const", "proj"):
        node[1] = rename(node[1], names)
    for x in node[1:]:
        restore(x, names)


def read_output(output):
    graph, constants = {}, {}
    for line in output:
        key, *parts = json.loads(line)
        if key == "edge":
            n, mod, public, _, ty, val = parts
            graph[n] = (mod, public, set(ty), set(val))
        else:
            require(key not in constants, key)
            constants[key] = parts
    return graph, constants


def dump(keys, src=None, tool=None):
    env = dict(os.environ)
    if tool:
        env["PATH"] = str(tool.resolve()) + os.pathsep + env["PATH"]
    with TemporaryDirectory() as tmp:
        path = Path(tmp, "keys")
        path.write_text("\n".join(keys) + "\n")
        cmd = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", HERE / "Compare.lean", "source" if src else "port", path]
        data = subprocess.check_output(cmd, cwd=src, env=env)
        return read_output(data.splitlines())


def closure(graph, seeds, types=False):
    seen = set(seeds)
    while True:
        more = {n for n, (_, _, ty, val) in graph.items()
                if not seen.isdisjoint(ty) or (not types and not seen.isdisjoint(val))}
        if more <= seen:
            return {n for n, (mod, public, _, _) in graph.items()
                    if public and n in seen and mod.startswith(("SSA.SC.Std.", "SSA.SC.Conc."))}
        seen |= more


def compare(src, graph, source, port, old, chosen, aliases):
    seeds = {r.split("\t")[0] for r in (TESTS / "krishnaswami-ro-tot-generic/names.tsv").read_text().splitlines()}
    seeds.add("SSA.Ref.SafeRel.RoInvTotAtR")
    all_names = closure(graph, seeds)
    require(all_names == chosen.keys(), f"Closure mismatch {all_names ^ chosen.keys()}")
    direct = closure(graph, seeds, types=True)
    names = history()
    names.update((n, r["target"]) for n, r in chosen.items())
    short = [n.removeprefix("SSA.SC.Std.").removeprefix("SSA.Ref.") for n in aliases]
    for n, r in chosen.items():
        if r["pin"] == EARLY[:8]:
            require((n in direct) == (r["depends"] == "type"), n)
        mod, levels, params, ty, val = source[n]
        require(mod == "SSA.SC." + r["module"].rsplit(".", 1)[0], n)
        restore(ty, names)
        restore(val, names)
        require(port[r["target"]] == [API + r["module"], levels, params, ty, val], n)
        scripts.compare(r, old, src, short)
    for seed in ("SSA.Ref.CCtxDer", "SSA.SC.CtxEqAt"):
        print(f"{len(closure(graph, [seed]))} SC declarations reached from {seed}.")
    print(f"Matched {len(chosen)} compiled signatures, two definition bodies and all normalized source scripts.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--authors", nargs=3, type=Path, metavar=("REPO", "EARLY_LEAN", "LATE_LEAN"))
    parser.add_argument("--author-bin", type=Path)
    args = parser.parse_args()
    rows, old, latest, aliases = versions()
    _, port = dump([r["target"] for r in rows])
    require(digest(port) == TYPES, "Compiled public interface or definitions changed")
    bodies = {r["target"]: scripts.body(scripts.implemented(r)) for r in rows if r["depends"] != "alias"}
    require(digest(bodies) == SCRIPTS, "Implementation scripts changed")
    print(f"Matched {len(port)} public constants and {len(bodies)} implementation fingerprints.")
    if args.authors:
        repo, first, last = args.authors
        require(list(manifest(repo, rows)) == (HERE / "source.tsv").read_text().splitlines(), "Source hashes")
        for rev, src, subset, renames in ((EARLY, first, old, []), (LATE, last, latest, aliases)):
            inputs(repo, rev, src)
            graph, source = dump(subset, src, args.author_bin)
            compare(src, graph, source, port, old, subset, renames)


if __name__ == "__main__":
    main()
