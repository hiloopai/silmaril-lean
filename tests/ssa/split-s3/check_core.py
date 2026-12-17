"""Compare Neel Krishnaswami's split S3 core. Source inputs are optional and local."""

import argparse
from functools import lru_cache
from hashlib import sha1
import json
from pathlib import Path
import re
import tempfile

from drivers import audit, replay
from split import API, BASE, BODIES, HERE, INPUTS, MAP, NS, PIN, POOL, STEMS, prior, split

EARLIER = [*prior.EARLIER, prior.ROOT + ".Thms"]
ORDERS = [EARLIER + [API + ".Thms"], [API + ".Thms"] + EARLIER[::-1]]
FIXTURES = [Path("tests/ssa") / (n + ".lean") for n in [
    "lazy-back-start/Examples", "unif-forward/History", "unif-forward/Examples", "forward-guard/Return",
]]
CLIENTS = [d / (n + ".lean") for d in [HERE, prior.HERE] for n in ["Cases", "Clients"]]
RECORD = "7d0181cf5d5f3d751461b2debf26be2f9c400906f8f2faa21105d1564f12b627"
LIBRARY = "aa5521021813fae7423a7bedaceb68a59793154dd0ebe6a65cd82832ef4f0f03"
require, run = prior.require, prior.run


def inventory(files):
    records = []
    for path, data in files.items():
        if path.stem not in {"Defs", "Thms"}:
            continue
        stem = path.parent.name
        text = data.decode()
        decls = list(re.finditer(r"^(def|structure|instance|theorem) (\S+)", text, re.M))
        for i, decl in enumerate(decls):
            kind, key = decl.groups()
            records.append((stem, POOL + key, kind))
            if kind == "structure":
                end = decls[i+1].start() if i + 1 < len(decls) else None
                body = text[decl.end():end]
                fields = re.findall(r"^  (\w+) :", body, re.M)
                if "extends FwdAtW" in body:
                    fields.append("toFwdAtW")
                suffix = [(n, "projection") for n in fields]
                suffix += [("mk", "ctor"), ("rec", "rec")]
                suffix += [(n, "helper") for n in ("mk._flat_ctor", "recOn", "casesOn")]
                records.extend((stem, POOL + key + "." + n, tag) for n, tag in suffix)
    names = {n: n.replace(POOL, NS + ".", 1) for _, n, k in records
             if k in {"structure", "instance", "theorem", "def"}}
    require(len(records) == len({n for _, n, _ in records}) == 83, "Wrong core inventory")
    require(len(names) == 38 and names == dict(prior.rows(MAP)), "Wrong name map")
    return sorted(records)


def source(repo, directory, files):
    texts = {}
    for path, before, after in prior.rows(INPUTS)[1:]:
        for revision, blob in [(BASE, before), (PIN, after)]:
            row = run("git", "ls-tree", revision, "--", path, cwd=repo).split()
            require((row[2].decode() if row else "-") == blob, "Wrong blob at " + revision + " " + path)
        texts[Path(path).stem] = run("git", "cat-file", "blob", after, cwd=repo).decode()
    require(set(texts) == set(STEMS) and files == split(texts), "Different source split")
    paths = ["lean/SSA.lean", "lean/SSA", "lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain"]
    listing = run("git", "ls-tree", "-r", PIN, "--", *paths, cwd=repo).decode()
    count = 0
    for row in listing.splitlines():
        info, path = row.split("\t")
        if path not in paths and not path.endswith(".lean"):
            continue
        data = (directory / path.removeprefix("lean/")).read_bytes()
        blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(blob == info.split()[2], "Different local input " + path)
        count += 1
    require(count == 1049, "Incomplete SSA build inputs")
    require(b"version 4.34.0," in run("lake", "env", "lean", "--version", cwd=directory), "Wrong compiler")


@lru_cache(maxsize=1)
def search_path():
    return run("lake", "env", "printenv", "LEAN_PATH").decode().strip()


def lean(tmp, *args, cwd=".", root=None):
    # Lake prepends its build directories. A stale tests/ tree in any of
    # them must never take precedence over the clients we just compiled.
    path = ["env", f"LEAN_PATH={tmp}:{search_path()}"] if cwd == "." else []
    return run("lake", "env", *path, "lean", *prior.FLAGS, "-R", root or tmp, *args, cwd=cwd)


def compile_clients(tmp):
    for path in FIXTURES + CLIENTS:
        src = path.resolve().relative_to(Path.cwd())
        output = tmp / src.with_suffix(".olean")
        output.parent.mkdir(exist_ok=True, parents=True)
        lean(tmp, "-o", output, src, root=".")


def compare(tmp, mode, imports, directory="."):
    data = lean(tmp, "--run", tmp / "Audit.lean", mode, tmp / "table", tmp / "map",
                tmp / "keys", *imports, cwd=directory)
    require(prior.digest(data) == RECORD, f"Different {mode} declarations or proof references")
    count = 0
    for line in data.splitlines():
        _, (_, (tag, (_, (_, (_, body))))) = json.loads(line)
        if tag == "theorem":
            count += len(body)
    require(count == 40, "Wrong number of named theorem references")


def verify(opts, tmp):
    require(prior.digest(MAP.read_bytes()) ==
            "2e7f3439e6b9e216e675db6a803c6baf58ea7856005f15cb7c5a95e9c0c959a2", "Different map")
    require(prior.digest(INPUTS.read_bytes()) ==
            "76b466bb2bf3c4550fb1352527f745d3e6bef0c88d2dd612a4d5f0e65836429f", "Different inputs")
    roots = [Path(m.replace(".", "/")) for m in (API, BODIES)]
    paths = {p for d in roots for p in d.rglob("*.lean")}
    listing = "".join(f"{p.as_posix()}\t{prior.digest(p.read_bytes())}\n" for p in sorted(paths))
    require(prior.digest(listing.encode()) == LIBRARY, "Different split source files")
    files = {p: p.read_bytes() for p in paths if p.parent not in roots}
    entries = inventory(files)
    (tmp / "Audit.lean").write_text(audit())
    (tmp / "table").write_text("".join("\t".join(row) + "\n" for row in entries))
    (tmp / "keys").write_text("".join(n + "\n" for _, n, k in entries if k == "theorem"))
    layers = prior.layers() + [dict(prior.rows(prior.MAP)), dict(prior.rows(MAP))]
    prior.write_map(tmp / "map", layers)
    if opts.repo:
        directory = opts.lean_dir or opts.repo / "lean"
        source(opts.repo, directory, files)
        compare(tmp, "source", ["SSA"], directory)
        print("Regenerated all 20 split modules and verified impact and the original Lean 4.34 export.")

    compile_clients(tmp)
    checks = "".join("#check @" + prior.lookup(n, layers) + "\n" for _, n, _ in entries)
    for order in ORDERS:
        compare(tmp, "port", order)
        imports = "module\n" + "".join("import " + m + "\n" for m in order)
        for path in CLIENTS:
            content = path.read_text().removeprefix("module\n")
            if path == HERE / "Cases.lean":
                content += "\n" + checks
            (tmp / "Order.lean").write_text(imports + content)
            lean(tmp, tmp / "Order.lean")
    print("Both import orders match 83 declarations and 40 named proof references.")
    if opts.replay:
        (tmp / "Replay.lean").write_text(replay())
        print(lean(tmp, "--run", tmp / "Replay.lean", tmp / "table", *EARLIER).decode(), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store with both SSA revisions")
    parser.add_argument("--lean-dir", type=Path, help="built f590ad4c Lean project, defaults to REPO/lean")
    parser.add_argument("--replay", action="store_true", help="replay the library and compiled clients")
    opts = parser.parse_args()
    if opts.lean_dir and not opts.repo:
        parser.error("--lean-dir requires the local Git store")
    with tempfile.TemporaryDirectory() as tmp:
        verify(opts, Path(tmp))
