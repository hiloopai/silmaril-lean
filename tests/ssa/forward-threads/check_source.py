"""Check Neel Krishnaswami's forward thread proofs without downloading any sources."""

import argparse
from collections import Counter
from functools import cache
from importlib import import_module
from pathlib import Path
import json
import re
from tempfile import TemporaryDirectory

import owners
import tables
import threads
import unions
from threads import BASE, FIRST, LAST

s4 = import_module("forward-s4.check_source")
prior = import_module("free-shown.check_source")
HERE = tables.HERE
ORDER = [owners.ROOT + stem + ".Thms" for stem in (
    "Current", "FreeShown", "ForwardStep", "ForwardHeap",
    "StageInvariant", "FwdEnvRest", "ForwardNames")]
CLIENTS = ("Thread", "PrivateSlots", "Boundary", "Occupied")
FIXTURES = [Path("tests/ssa") / (key + ".lean") for key in (
    "lazy-back-start/Examples", "unif-forward/History", "unif-forward/Examples",
    "forward-guard/Return", "forward-step/Return")]
ROOTS = [Path("Silmaril") / d / "KrishnaswamiForwardThreads" for d in ("SSA", "Proofs/SSA")]
SCRIPTS = "b7aab810162c5dd37399ca8d6398e3b05389869595e69bb04f737f7c397c4e4d"
MAPS = {
    FIRST: "4f995cd59ffe7c5836cba9e506252c76898b9f073f6be7b87e7508762cdb6973",
    LAST: "33c3ecdcaa20e892239a46179c05331ce592b2c03c6cb1fedfee63387ff4af36",
}
COMPILED = {
    FIRST: "396b7629a250e7783b4dc80207c2f46c3d922611ba06fd7601881fcc36c0d913",
    LAST: "ed5552ff774cd0e4072b5411e947dba902626b92862b5746d9c1fc07b3a6f81b",
}
# Compiler records with the original finite-set operator and instance names.
SOURCE_UNIONS = {
    FIRST: (435, "f0d1f91461778ef642bdb98294875e69abd5f24767859b99242290be5e3f945c"),
    LAST: (507, "5adb19a3c16a5ba30dacc2d7059f6de302e13fb89fc330bf4b75c5ff62f5504d"),
}
# The expanded SSA lists include proof-only equations and simplifier lemmas.
# Pin each side separately and compare their exact difference in source mode.
SSA_REFS = {
    FIRST: ("6efc6e18c6448a54c0cd450d0f25f43da4b4a0ac547ad0e8c7ddb7e7f3c9e035",
            "82d5c687497397f47e15f0163321cb44cd8a5cfc14d74f7e54482760c2ce654c"),
    LAST: ("66b01461facb587f545f3fbc5239d8b148ed28cfe199451b7e732ac532cdd1bb",
           "547e97c8e33923ac66b67c5aecec392c6a78cc5f0e1c459c36b4942d0e73a01f"),
}
digest, require = prior.digest, prior.require


def inputs(repo):
    def git(*args):
        return prior.run("git", "--no-replace-objects", "-C", repo, *args)

    @cache
    def blob(pin, path):
        return git("cat-file", "blob", f"{pin}:{path}")

    editions = {}
    for pin in (BASE, FIRST, LAST):
        listing = git("ls-tree", "--name-only", pin + ":lean/SSA/SC/Thread")
        stems = [s[:-5] for s in listing.decode().splitlines() if
                 s.startswith(("PoolLazyFwd", "PoolLazyS4")) and s.endswith(".lean")]
        editions[pin] = {s: blob(pin, threads.path(s)).decode() for s in stems}
        rows = threads.records(editions[pin]).values()
        private = Counter(r[1] for r in rows if r[1].startswith("private "))
        require(private == {"private theorem": 13, "private def": 1} and
                len(rows) - 14 == {BASE: 244, FIRST: 339, LAST: 358}[pin],
                f"Different public or private command count at {pin[:8]}")

    for a, b in zip(threads.PINS, threads.PINS[1:]):
        require(git("show", "-s", "--format=%P", b).decode().strip() == a, f"Wrong parent of {b}")
        changed = git("diff", "--no-renames", "--name-only", a, b, "--", "lean/*.lean",
                      "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain")
        expected = set()
        if b in editions:
            prev = editions[BASE if b == FIRST else FIRST]
            expected = {threads.path(s) for s, text in editions[b].items() if prev.get(s) != text}
            header = "lean/SSA/SC.lean"
            expected.add(header)
            extra = {"import SSA.SC.Thread." + k for k in editions[b].keys() - prev.keys()}
            new = blob(b, header).decode().splitlines()
            old = blob(BASE if b == FIRST else FIRST, header).decode().splitlines()
            require(len(new) == len(old) + len(extra) and set(new) - set(old) == extra and
                    [s for s in new if s not in extra] == old, "Changed SC import list")
        require(expected == set(changed.decode().splitlines()), f"Different Lean increment at {b}")
    return blob, editions


def library():
    files = {p: p.read_bytes() for root in ROOTS for p in root.rglob("*.lean")}
    listing = "".join(f"{p.as_posix()}\t{digest(b)}\n" for p, b in sorted(files.items()))
    require(len(files) == 179 and digest(listing.encode()) == SCRIPTS, "Different split modules")
    names = {pin: (HERE / (pin[:8] + ".tsv")).read_bytes() for pin in threads.GROUP}
    require(all(digest(b) == MAPS[pin] for pin, b in names.items()), "Different thread maps")
    return files, names


def export(tmp, pin, mode, project):
    # Use the selected compiler and put the freshly built driver ahead of Lake's outputs.
    with TemporaryDirectory() as dest:
        driver = Path(dest) / "ForwardAudit.lean"
        driver.write_text(unions.raw_driver(s4.AUDIT.with_name(driver.name)))
        prior.run("lake", "env", "lean", *prior.FLAGS, "-R", dest, "-o", driver.with_suffix(".olean"),
                  driver, cwd=project)
        path = prior.run("lake", "env", "printenv", "LEAN_PATH", cwd=project).decode().strip()
        return prior.run("lake", "env", "env", f"LEAN_PATH={dest}:{path}", "lean", *prior.FLAGS,
                         "-R", HERE, "--run", HERE / "Audit.lean", mode, tmp / (pin[:8] + ".tsv"),
                         tmp / "order", tmp / "prior.tsv", cwd=project)


def compiled(tmp, pin, mode, project=Path(".")):
    data = export(tmp, pin, mode, project)
    shared, sep, refs = data.partition(b"SSA references\n")
    source = mode == "source"
    count, raw = SOURCE_UNIONS[pin]
    require(digest(shared) == (raw if source else COMPILED[pin]), f"Different raw {mode} export at {pin[:8]}")
    unions.check_operator(project, source, prior.run)
    shared = unions.normalize(shared, source, count)
    require(digest(shared) == COMPILED[pin], f"Different {mode} declarations or theorem uses at {pin[:8]}")
    raw_source, raw_port = SSA_REFS[pin]
    require(sep and digest(refs) == (raw_source if mode == "source" else raw_port),
            f"Changed {mode} SSA proof dependencies")
    print(f"{mode} matched the {pin[:8]} inventory, {count} paired unions and theorem references.")
    return {p: set(uses) for _, (p, uses) in map(json.loads, refs.splitlines())}


def compare_uses(tmp, pin, source, port):
    layers = prior.layers() + [dict(prior.rows(prior.MAP))]
    old = {n: p for _, n, p, _ in prior.rows(tmp / "prior.tsv")[1:]}
    selected = {n: p for _, n, p, _ in prior.rows(tmp / (pin[:8] + ".tsv"))[1:]}
    layers += [old, selected]
    explicit = {n: p for layer in layers for n, p in layer.items()}

    def lookup(n):
        # An unchanged extension may have an earlier owner than its carrier.
        return explicit[n] if n in explicit else prior.lookup(n, layers)

    require(source.keys() == port.keys(), "Different named proofs")
    added, removed = [], []
    for proof, names in source.items():
        expected = set(map(lookup, names))
        added.extend((proof, n) for n in port[proof] - expected)
        removed.extend((proof, n) for n in expected - port[proof])
    # Rewriting ftrN twice would generate a second copy of its equation.
    require(removed == [(threads.namespace(pin) + ".ftr_own_ok",
                         threads.namespace(FIRST) + ".ftrN.eq_1")], "Missing SSA reference")
    simple = {"SSA.FMap.val_empty", "SSA.FMap.dom_empty"} | {
        "SSA.Pool.Cfg.smul_" + field for field in ("pool", "rest", "out", "tok")}
    require(len(added) == (2 if pin == FIRST else 25) and all(n in simple for _, n in added),
            "Unexpected simplifier references")
    print(f"{pin[:8]} used {len(added)} extra simplifier references and avoided ftrN.eq_1.")


def clients(tmp):
    path = prior.run("lake", "env", "printenv", "LEAN_PATH").decode().strip()

    def lean(*args):
        return prior.run("lake", "env", "env", f"LEAN_PATH={tmp}:{path}", "lean", *prior.FLAGS, *args)

    roots = [threads.ROOT + "." + name + ".Thms" for name in threads.GROUP.values()]
    all_imports = ORDER + roots + [threads.ROOT + ".Thms"]
    sources = [(HERE / (name + ".lean")).relative_to(Path.cwd()) for name in CLIENTS]
    for src in FIXTURES + sources:
        dest = tmp / src.with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        lean("-o", dest, src)
        if src in FIXTURES:
            continue
        for order in (all_imports, all_imports[::-1]):
            imports = "module\n" + "".join("import " + n + "\n" for n in order)
            (tmp / "Client.lean").write_text(imports + src.read_text().removeprefix("module\n"))
            lean("-R", tmp, tmp / "Client.lean")
    guide = (owners.DOC / "krishnaswami-forward-threads.md").read_text()
    examples = re.findall(r"^```lean\n(.*?)^```$", guide, flags=re.M | re.S)
    require(len(examples) == 1, "Missing import example")
    (tmp / "Guide.lean").write_text(examples[0])
    lean("-R", tmp, tmp / "Guide.lean")
    print(lean("--run", HERE / "Replay.lean", *ORDER).decode(), end="")


def check(tmp, repo, builds):
    history = owners.read_history()
    actual = library()
    tables.write(tmp, history)
    (tmp / "order").write_text("".join(n + "\n" for n in ORDER))
    original = {}
    if repo:
        blob, editions = inputs(repo)
        require(owners.split(editions, history) == actual, "Different source split or name tables")
        for pin, directory in zip((FIRST, LAST), builds, strict=True):
            import_module("liberal-join.check_source").check_build(directory, blob, pin, editions[pin])
            original[pin] = compiled(tmp, pin, "source", directory)
        print("Regenerated the two editions and their maps from pinned Lean inputs.")
    for pin in (FIRST, LAST):
        for mode in ("port", "reverse"):
            refs = compiled(tmp, pin, mode)
            if mode == "port" and repo:
                compare_uses(tmp, pin, original[pin], refs)
    clients(tmp)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, nargs="?", help="local Git store with all three pins")
    parser.add_argument("builds", type=Path, nargs="*", help="built Lean directories at 13afee2b then 3d458426")
    opts = parser.parse_args()
    if opts.repo and len(opts.builds) != 2:
        parser.error("supply the Git store and both original builds, or no arguments")
    with TemporaryDirectory() as tmp:
        check(Path(tmp), opts.repo, opts.builds)
