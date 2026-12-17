"""Verify Neel Krishnaswami's free-copy edition. Optional inputs are local and read-only."""

import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from shown import BASE, HERE, PIN, POOL, PROOFS, ROOT, cmds, split

DOC = Path("docs/ssa/ssa-v2")
CUMULATIVE = Path("tests/ssa/cumulative")
MAP = HERE / "e2a996fe.tsv"
INPUTS = HERE / "inputs.tsv"
EARLIER = ["Silmaril.SSA.Krishnaswami" + k + ".Thms" for k in
           ["Eacde6ef", "ForwardS4", "PEProved", "ForwardChain", "ForwardGuard"]]
ORDERS = [EARLIER + [ROOT + ".Thms"], [ROOT + ".Thms"] + EARLIER[::-1]]
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true"]
OFFLINE = dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1",
               GIT_NO_REPLACE_OBJECTS="1", LAKE_NO_CACHE="1")
MAP_HASH = "0aeb601d17ca4157ff5192c56338baf23046871a80e660dadb6585c18867e4a1"
INPUT_HASH = "3705de4c25e07c75ddcc25877e453334e0743d5acc7bf2f38170045679161efc"
SPLIT_HASH = "847699bdc0746b80e415182ed64931dc9a00b0f9894a887bbab3cd043ecd7076"
RECORD_HASH = "e5e2205521014f0a182a2aa9c5dee22a11bb989721df838e4cf6dec7f3a1f86a"
NEW = {POOL + "LzSt." + n for n in ["shown_start", "shown_cell_val", "shown_cell_nf"]}

# File-private commands outside the proof closure. Keep tkn_eq_tk, used by simp.
OMIT = {
    "EnvE": "FMap.glue FMap.join_unstrip join_unstrip Tbl.graft Tbl.ext' TAct.transfer EAct.transfer gv_disj",
    "InvEnv": "ojoin_ne_none_right cells_emp",
    "InvStep": "ojoin_some disj_of_sub",
    "InvThr": "tok_W1 own_ojoin_none'",
    "Run": "bk_tr_step",
    "ThrNode": "TAct.entOk EntOk.congr TAct.ent_det",
}


def require(ok, what):
    if not ok:
        raise ValueError(what)


def digest(data):
    return sha256(data).hexdigest()


def rows(path):
    return [line.split("\t") for line in path.read_text().splitlines()]


def run(*args, cwd=".", output=None):
    proc = subprocess.run(args, cwd=cwd, env=OFFLINE,
                          stdout=subprocess.PIPE if output is None else output, check=False)
    if proc.returncode:
        raise RuntimeError(f"{args[0]} failed: {(proc.stdout or b'')[-2000:].decode(errors='replace')}")
    return proc.stdout


def belongs(n, prefixes):
    while n:
        if n in prefixes:
            return n
        n = n.rpartition(".")[0]
    return None


def layers():
    # The final guard inventory includes the complete chain and S4 files.
    pins = ("names f103e7f4 1eb1e67f 93091d3d c89fc0e2 75aa5910 2a3fbcd1 35c1ddb8 "
            "4648594c 292a0645 2e3b0cdc dd41cec8 6807f849 710257e1 "
            "9a240ab8 c5ae4fbf 5da8f37b c314fd3e e4af7af9 eacde6ef").split()
    maps = [dict(rows(CUMULATIVE / (pin + ".tsv"))) for pin in pins]
    for key in ["pe-proved", "forward-guard-4e6bef02"]:
        maps.append({s: t for _, s, t, *_ in rows(DOC / (key + "-names.tsv"))[1:]})
    return maps


def lookup(name, maps):
    for layer in reversed(maps):
        prefix = belongs(name, layer)
        if prefix:
            return layer[prefix] + name[len(prefix):]
    return name


def write_map(path, maps):
    names = sorted(set().union(*maps))
    path.write_text("".join(n + "\t" + lookup(n, maps) + "\n" for n in names))


def inventory(files):
    entries = []
    for path, text in files.items():
        if path.stem not in {"Defs", "Thms"}:
            continue
        stem = path.parent.name
        pattern = r"^(theorem|structure|inductive|instance|def|abbrev) ([\w.']+)\b"
        declarations = list(re.finditer(pattern, text.decode(), re.M))
        for i, match in enumerate(declarations):
            kind, n = match.groups()
            entries.append((stem, POOL + n, kind))
            if kind not in {"structure", "inductive"}:
                continue
            end = declarations[i + 1].start() if i + 1 < len(declarations) else None
            body = text.decode()[match.end():end]
            suffixes = [("rec", "rec"), ("casesOn", "helper"), ("recOn", "helper")]
            if kind == "structure":
                suffixes += [("mk", "ctor"), ("mk._flat_ctor", "helper")]
                suffixes += [(k, "projection") for k in re.findall(r"^  ([\w']+) :", body, re.M)]
            else:
                suffixes += [(k, "ctor") for k in re.findall(r"^  \| ([\w']+)", body, re.M)]
            entries.extend((stem, POOL + n + "." + k, tag) for k, tag in suffixes)
    require(len(entries) == len({n for _, n, _ in entries}) == 261, "Incomplete header inventory")
    return sorted(entries)


def boundaries(entries):
    stems = {m for m, _, _ in entries}
    names = {s for _, s, k in entries if k == "theorem"}
    for doc in ["pool-lazy-back-ok", "pool-lazy-back-start", "liberal-join", "unif-counting",
                "unif-forward", "liberal-sound", "forward-guard-4e6bef02"]:
        for m, s, _, k, *_ in rows(DOC / (doc + "-names.tsv"))[1:]:
            if m in stems and k == "theorem":
                names.add(s)
    require(len(names) == 266, "Incomplete proof boundaries")
    return names


def check_git(repo, files, keys):
    inputs = {}
    changed = set()
    for path, old, new in rows(INPUTS)[1:]:
        if old != new:
            changed.add(path)
        for rev, expected in [(BASE, old), (PIN, new)]:
            actual = run("git", "rev-parse", rev + ":" + path, cwd=repo).decode().strip()
            require(actual == expected, "Wrong blob for " + path)
        if path.endswith(".lean"):
            inputs[Path(path).stem] = run("git", "cat-file", "blob", new, cwd=repo).decode()
    delta = run("git", "diff", "--no-renames", "--name-only", BASE, PIN, cwd=repo).decode().splitlines()
    require(len(inputs) == 36 and len(changed) == 18 and set(delta) == changed, "Wrong Git delta")
    found = {n for src in inputs.values() for n, k, *_ in cmds(src) if k == "theorem"}
    require(keys == found, "Different original proof boundaries")
    skipped = {("PoolLazyBack" + stem, POOL + n) for stem, names in OMIT.items() for n in names.split()}
    regenerated = split(inputs, dict(rows(MAP)), skipped)
    require(files == regenerated, "Regeneration differs from the tracked headers or proofs")
    print("Regenerated all 79 split modules from the 36 recorded source files.")


def check_build(repo, directory, pin):
    paths = ["lean/SSA.lean", "lean/SSA", "lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain"]
    listing = run("git", "ls-tree", "-r", pin, *paths, cwd=repo).decode().splitlines()
    found = set()
    for entry in listing:
        info, path = entry.split("\t")
        if not (path.endswith(".lean") or path in paths):
            continue
        local = directory / path.removeprefix("lean/")
        data = local.read_bytes()
        blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(blob == info.split()[-1], f"Different build input at {pin[:8]}: {path}")
        found.add(local)
    require(len(found) == 991, "Incomplete SSA build inputs")
    for pkg in json.loads((directory / "lake-manifest.json").read_bytes())["packages"]:
        loc = directory / ".lake" / "packages" / pkg["name"]
        require(run("git", "rev-parse", "HEAD", cwd=loc).decode().strip() == pkg["rev"], pkg["name"])
    require(b"version 4.34.0," in run("lake", "env", "lean", "--version", cwd=directory), "Wrong compiler")


def export(directory, mode, scratch, imports):
    data = run("lake", "env", "lean", *FLAGS, "-R", HERE, "--run", HERE / "Audit.lean",
               mode, scratch / "table", scratch / "new", scratch / "lemmas", *imports, cwd=directory)
    require(digest(data) == RECORD_HASH, f"Different compiler export in {mode} mode")
    return data


def client_checks(scratch, entries, before, after):
    # Elaborate references to both editions in a fresh client namespace.
    names = {lookup(n, after) for _, n, _ in entries}
    names.update(lookup(n, before) for _, n, _ in entries if n not in NEW)
    require(len(names) == 519, "Colliding versions")
    checks = "\n".join(f"#check @{n}" for n in sorted(names))
    for imports in ORDERS:
        code = "module\n" + "".join(f"import {m}\n" for m in imports)
        for path in [HERE / "Cases.lean", HERE / "Clients.lean", HERE.parent / "forward-guard/Clients.lean"]:
            body = path.read_text()
            require(body.startswith("module\n"), f"Not a module: {path}")
            statements = body.removeprefix("module\n")
            if path.name == "Cases.lean":
                statements += "\n" + checks + "\n"
            module = scratch / "Order.lean"
            module.write_text(code + statements)
            run("lake", "env", "lean", *FLAGS, "-R", scratch, module)
    print("Checked the previous and new clients and 519 references in both import orders.")


def cumulative(scratch, previous, current):
    # Add two command cases to a temporary copy. Reuse the library's
    # unmodified comparison of types, values, constructors and reductions.
    code = (CUMULATIVE / "Declarations.lean").read_text()
    anchor = '  | "verify" :: path :: base :: roots =>'
    require(code.count(anchor) == 1, "Unexpected cumulative command interface")
    modes = ('  | "free-old" :: p :: t :: ms => verify true p [t] ms (988, 22213, 22221)\n'
             '  | "free-new" :: p :: t :: ms => verify true p [t] ms (988, 22216, 22224)\n')
    driver = scratch / "Compare.lean"
    driver.write_text(code.replace(anchor, modes + anchor))
    for directory, exe in [(current, "encode"), (".", "compare")]:
        c = scratch / (exe + ".c")
        run("lake", "env", "lean", *FLAGS, "-R", scratch, "-c", c, driver, cwd=directory)
        run("lake", "env", "leanc", "-O2", "-o", scratch / exe, c, cwd=directory)
    for directory, tag in [(previous, "old"), (current, "new")]:
        dump = scratch / "dump.jsonl"
        with dump.open("wb") as stream:
            run("lake", "env", scratch / "encode", "export-113", output=stream, cwd=directory)
        compared = [run("lake", "env", scratch / "compare", "free-" + tag, dump,
                        scratch / tag, *order) for order in ORDERS]
        require(compared[0] == compared[1], "Order-dependent cumulative owners or comparison")
        print(f"Both orders agree on all {len(compared[0].splitlines())} {tag} source occurrences.")


def verify(opts, scratch):
    require(digest(MAP.read_bytes()) == MAP_HASH, "Different version map")
    require(digest(INPUTS.read_bytes()) == INPUT_HASH, "Different source inventory")
    trees = [Path(m.replace(".", "/")) / "Thread" for m in (ROOT, PROOFS)]
    files = {p: p.read_bytes() for t in trees for p in t.rglob("*.lean")}
    lines = "".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files))
    require(digest(lines.encode()) == SPLIT_HASH, "Different split modules")
    entries = inventory(files)
    keys = boundaries(entries)
    before = layers()
    after = [*before, dict(rows(MAP))]
    write_map(scratch / "old", before)
    write_map(scratch / "new", after)
    (scratch / "table").write_text("".join("\t".join(row) + "\n" for row in entries))
    (scratch / "lemmas").write_text("".join(n + "\n" for n in sorted(keys)))

    if opts.repo:
        check_git(opts.repo, files, keys)
        directory = opts.lean_dir or opts.repo / "lean"
        check_build(opts.repo, directory, PIN)
        export(directory, "source", scratch, ["SSA"])
        print("Verified the source impact and the original Lean 4.34 compiler export.")
        if opts.previous:
            check_build(opts.repo, opts.previous, BASE)
            cumulative(scratch, opts.previous, directory)
    for order in ORDERS:
        export(".", "port", scratch, order)
    print("Both orders match the recorded 261 declarations and 606 theorem uses.")
    client_checks(scratch, entries, before, after)
    if opts.replay:
        print(run("lake", "env", "lean", *FLAGS, "--run", HERE / "Replay.lean",
                  scratch / "table", *EARLIER).decode(), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local ssa-v2 Git store containing both pins")
    parser.add_argument("--lean-dir", type=Path, help="built e2a996fe project, defaults to REPO/lean")
    parser.add_argument("--previous", type=Path, help="built 4e6bef02 project for the two full comparisons")
    parser.add_argument("--replay", action="store_true", help="replay the library and compiled named clients")
    opts = parser.parse_args()
    if (opts.lean_dir or opts.previous) and not opts.repo:
        parser.error("Original project checks require the local Git store")
    with tempfile.TemporaryDirectory() as tmp:
        verify(opts, Path(tmp))


if __name__ == "__main__":
    main()
