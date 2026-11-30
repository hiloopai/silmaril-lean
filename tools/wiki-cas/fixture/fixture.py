#!/usr/bin/env python3
"""Builds, exports and kernel-checks the P10 wiki fixture (README.md has the overview).

    python3 -I tools/wiki-cas/fixture/fixture.py all     # = tools build export negatives check summary
    python3 -I tools/wiki-cas/fixture/fixture.py <step>

Scratch (fixture repos, Lake builds, nanoda and cov-kernel-checker, checker state, logs) goes to
$FIXTURE_SCRATCH (default: fixture/.scratch). Outputs: exports/, expected.json, and the same
document at $FIXTURE_SUMMARY (default: a summary file in the scratch directory).
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

FIXTURE = Path(__file__).resolve().parent
EXPORTS = FIXTURE / "exports"
SCRATCH = Path(os.environ.get("FIXTURE_SCRATCH", FIXTURE / ".scratch"))
STATE = SCRATCH / "state"
SUMMARY = Path(os.environ.get("FIXTURE_SUMMARY", SCRATCH / "fixture.json"))
TOOLCHAIN_NAME = "leanprover/lean4:nightly-2026-10-30"
TOOLCHAIN = Path(os.environ.get("LEAN_TOOLCHAIN_DIR", Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains/leanprover--lean4-nightly---nightly-2026-10-30"))
NANODA_REPO = "https://github.com/ammkrn/nanoda_lib"
NANODA_REV = "0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929"
NANODA_SRC = SCRATCH / "src/nanoda_lib"
NANODA_PINNED = SCRATCH / "target/release/nanoda_bin"
KC_REV = "aab74aaa695d761d63bf8d187dd7eb0af654b9ed"
KC_SHA256 = "cdbf4d4760b66d4751b6f96c9fa653b507a6e8ffe4d14a7e6017759574a7593a"
KC_URL = ("https://github.com/hiloopai/covalence/releases/download/"
          f"kernel-checker-{KC_REV}/cov-kernel-checker-x86_64-unknown-linux-gnu.tar.gz")
KC = SCRATCH / "cov-kernel-checker" / KC_REV / "bin/cov-kernel-checker"

VERSIONS = ("v1", "v2")
MODULES = ["Wiki", "Wiki.Order", "Wiki.Relation"]
O, R = "Wiki.Order.", "Wiki.Relation."
AXIOMS = [O + "α", O + "le", O + "le_refl", O + "le_trans", R + "β", R + "R", R + "R_symm"]
THEOREMS = {"v1": [O + "le_trans3", O + "le_trans3'", R + "R_swap"],
            "v2": [O + "le_trans3", O + "le_trans3'", O + "le_trans4", R + "R_swap"]}
DECLS = {v: AXIOMS[:4] + THEOREMS[v][:-1] + AXIOMS[4:] + THEOREMS[v][-1:] for v in VERSIONS}  # source order
NEGATIVES = {  # file stem -> (expected verdict, construction)
    "R_swap-v1-witness-v2-theory": ("rejected", "exports/v2/R_swap.ndjson (v2 R_symm : ∀ x y, R y x → R x y) "
                                    "with R_swap's value replaced by the v1 proof term fun a b h => R_symm a b h "
                                    "from exports/v1/R_swap.ndjson; expected kernel error: type mismatch"),
    "le_trans3-missing-le_trans": ("rejected", "exports/v1/le_trans3.ndjson without the Wiki.Order.le_trans "
                                   "declaration its proof uses; expected kernel error: unknown constant"),
    "le_refl-le_trans-swapped": ("accepted", "exports/v1.ndjson with the independent axioms le_refl and "
                                 "le_trans declared in swapped order"),
}


def text(b) -> str:
    return b.decode() if isinstance(b, bytes) else (b or "")


def sha256(path) -> str:
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def rel(path: Path) -> str:
    return path.relative_to(FIXTURE).as_posix()


def short(name: str) -> str:
    return name.rsplit(".", 1)[1]


def tool_env() -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN"))}
    env.update(PATH=f"{TOOLCHAIN / 'bin'}:{os.environ['PATH']}", LEAN_NUM_THREADS="2",
               TMPDIR=str(SCRATCH / "tmp"), XDG_CACHE_HOME=str(SCRATCH / "cache"))
    return env


def run(cmd, cwd=None, stdout=subprocess.PIPE, env=None, check=True):
    start = time.monotonic()
    p = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env or tool_env(), stdout=stdout,
                       stderr=subprocess.PIPE, timeout=1800)
    p.seconds = round(time.monotonic() - start, 3)
    if check and p.returncode:
        sys.exit(f"fixture: {' '.join(map(str, cmd))} exited {p.returncode}\n{text(p.stdout)}{text(p.stderr)}")
    return p


def save(step: str, data) -> None:
    STATE.mkdir(parents=True, exist_ok=True)
    (STATE / f"{step}.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def load(step: str):
    return json.loads((STATE / f"{step}.json").read_text())


# --- lean4export 3.1 NDJSON: names, levels, expressions (nested tuples) and declarations ----------

def dotted(name: tuple) -> str:
    return ".".join(map(str, name))


class Export:
    KINDS = {"bvar", "sort", "const", "app", "lam", "forallE"}  # everything else is unsupported here

    def __init__(self, path: Path):
        lines = path.read_text().splitlines()
        self.meta = lines[0]
        if "meta" not in json.loads(self.meta):
            raise ValueError(f"{path}: first line is not export metadata")
        names, levels, exprs, self.decls = {0: ()}, {0: ("zero",)}, {}, []
        for line in lines[1:]:
            d = json.loads(line)
            for key, table in (("in", names), ("il", levels), ("ie", exprs)):
                if key in d:
                    if d[key] != len(table):
                        raise ValueError(f"{path}: {key} {d[key]} is out of sequence")
                    (kind, v), = [(k, v) for k, v in d.items() if k != key]
                    break
            if "in" in d:
                names[d["in"]] = names[v["pre"]] + ((v["str"],) if kind == "str" else (v["i"],))
            elif "il" in d:
                levels[d["il"]] = (("succ", levels[v]) if kind == "succ" else ("param", names[v]) if kind == "param"
                                   else (kind, levels[v[0]], levels[v[1]]))
            elif "ie" in d:
                if kind not in self.KINDS:
                    raise ValueError(f"{path}: unsupported expression kind {kind}")
                exprs[d["ie"]] = (
                    ("bvar", v) if kind == "bvar" else ("sort", levels[v]) if kind == "sort"
                    else ("const", names[v["name"]], tuple(levels[u] for u in v["us"])) if kind == "const"
                    else ("app", exprs[v["fn"]], exprs[v["arg"]]) if kind == "app"
                    else (kind, names[v["name"]], v["binderInfo"], exprs[v["type"]], exprs[v["body"]]))
            else:
                (kind, v), = d.items()
                if kind not in ("axiom", "thm"):
                    raise ValueError(f"{path}: unsupported declaration kind {kind}")
                decl = {"kind": kind, "name": names[v["name"]], "levelParams": [names[n] for n in v["levelParams"]],
                        "type": exprs[v["type"]], "typeNode": v["type"]}
                if kind == "axiom":
                    decl["isUnsafe"] = v["isUnsafe"]
                else:
                    decl.update(value=exprs[v["value"]], all=[names[n] for n in v["all"]])
                self.decls.append(decl)

    def decl(self, name: str) -> dict:
        return next(d for d in self.decls if dotted(d["name"]) == name)


def alpha(e: tuple) -> tuple:
    """The expression without binder names and binder info: lean4export's sharing key."""
    if e[0] in ("lam", "forallE"):
        return (e[0], alpha(e[3]), alpha(e[4]))
    if e[0] == "app":
        return ("app", alpha(e[1]), alpha(e[2]))
    return e


def write(meta: str, decls: list[dict]) -> bytes:
    """Serializes declarations exactly as lean4export does (post-order, shared up to alpha)."""
    lines, names, levels, exprs = [meta], {(): 0}, {("zero",): 0}, {}

    def emit(obj):
        lines.append(json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False))

    def name(n):
        if n not in names:
            pre = name(n[:-1])
            body = {"num": {"pre": pre, "i": n[-1]}} if isinstance(n[-1], int) else {"str": {"pre": pre, "str": n[-1]}}
            names[n] = len(names)
            emit({"in": names[n], **body})
        return names[n]

    def level(u):
        if u not in levels:
            body = (level(u[1]) if u[0] == "succ" else name(u[1]) if u[0] == "param"
                    else [level(u[1]), level(u[2])])
            levels[u] = len(levels)
            emit({"il": levels[u], u[0]: body})
        return levels[u]

    def expr(e):
        key = alpha(e)
        if key not in exprs:
            k = e[0]
            body = (e[1] if k == "bvar" else level(e[1]) if k == "sort"
                    else {"name": name(e[1]), "us": [level(u) for u in e[2]]} if k == "const"
                    else {"fn": expr(e[1]), "arg": expr(e[2])} if k == "app"
                    else {"name": name(e[1]), "type": expr(e[3]), "body": expr(e[4]), "binderInfo": e[2]})
            exprs[key] = len(exprs)
            emit({"ie": exprs[key], k: body})
        return exprs[key]

    for d in decls:
        obj = {"name": name(d["name"]), "levelParams": [name(p) for p in d["levelParams"]]}
        for p in d["levelParams"]:
            level(("param", p))
        obj["type"] = expr(d["type"])
        if d["kind"] == "axiom":
            obj["isUnsafe"] = d["isUnsafe"]
        else:
            obj.update(value=expr(d["value"]), all=[name(a) for a in d["all"]])
        emit({d["kind"]: obj})
    return ("\n".join(lines) + "\n").encode()


def term(e: tuple, binders: bool):
    def lvl(u):
        return 0 if u[0] == "zero" else [u[0], dotted(u[1])] if u[0] == "param" else [u[0], *map(lvl, u[1:])]
    k = e[0]
    if k == "bvar":
        return ["bvar", e[1]]
    if k == "sort":
        return ["sort", lvl(e[1])]
    if k == "const":
        return ["const", dotted(e[1]), [lvl(u) for u in e[2]]]
    if k == "app":
        return ["app", term(e[1], binders), term(e[2], binders)]
    return [k, *([dotted(e[1]), e[2]] if binders else []), term(e[3], binders), term(e[4], binders)]


def alpha_digest(e: tuple) -> str:
    """sha256 of the compact JSON of `term(e, binders=False)`; equal iff alpha-equivalent."""
    return hashlib.sha256(json.dumps(term(e, False), separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()


def binder_spine(e: tuple) -> list[str]:
    out = []
    while e[0] in ("lam", "forallE"):
        out.append(dotted(e[1]))
        e = e[4]
    return out


def terms(d: dict) -> list[tuple]:
    return [d["type"], *([d["value"]] if "value" in d else [])]


def nodes(*roots: tuple):
    """Every distinct expression node reachable from `roots`, once."""
    seen, todo = set(), list(roots)
    while todo:
        e = todo.pop()
        if id(e) not in seen:
            seen.add(id(e))
            yield e
            todo += [e[1], e[2]] if e[0] == "app" else [e[3], e[4]] if e[0] in ("lam", "forallE") else []


def constants(d: dict) -> set[str]:
    return {dotted(e[1]) for e in nodes(*terms(d)) if e[0] == "const"}


def inspect(exp: Export) -> dict:
    found = list(nodes(*[t for d in exp.decls for t in terms(d)]))
    binders = [e for e in found if e[0] in ("lam", "forallE")]
    consts = {dotted(e[1]) for e in found if e[0] == "const"}
    names = [dotted(d["name"]) for d in exp.decls]
    return {"declarations": names, "constantsReferenced": sorted(consts),
            "onlyFixtureConstants": set(names) | consts <= set(DECLS["v2"]),
            "levelParams": sorted({dotted(p) for d in exp.decls for p in d["levelParams"]}),
            "expressionKinds": sorted({e[0] for e in found}),
            "sortLevels": [json.loads(s) for s in sorted({json.dumps(term(e, False)[1]) for e in found
                                                          if e[0] == "sort"})],
            "binderInfos": sorted({e[2] for e in binders}),
            "binderNamesWithNumericComponents": sorted({dotted(e[1]) for e in binders
                                                        if any(isinstance(c, int) for c in e[1])})}


def closure(exp: Export, name: str) -> set[str]:
    out, todo = set(), [name]
    while todo:
        n = todo.pop()
        if n not in out:
            out.add(n)
            todo += constants(exp.decl(n))
    return out


# --- steps -------------------------------------------------------------------------------------

def tools():
    """Pinned nanoda_bin 0.4.32 (built from source) and cov-kernel-checker (verified release)."""
    if not NANODA_SRC.exists():
        run(["git", "clone", "--quiet", NANODA_REPO, NANODA_SRC])
    run(["git", "-C", NANODA_SRC, "remote", "set-url", "--push", "origin", "DISABLED"])
    run(["git", "-C", NANODA_SRC, "-c", "advice.detachedHead=false", "checkout", "--quiet", NANODA_REV])
    cargo = dict(os.environ, CARGO_TARGET_DIR=str(SCRATCH / "target"), CARGO_BUILD_JOBS="3",
                 CARGO_NET_GIT_FETCH_WITH_CLI="true")
    run(["cargo", "build", "--release", "--locked", "--bin", "nanoda_bin"], cwd=NANODA_SRC, env=cargo)
    home = KC.parent.parent
    archive = home / "download/archive.tar.gz"
    if not (KC.is_file() and archive.is_file() and sha256(archive) == KC_SHA256):
        shutil.rmtree(home, ignore_errors=True)
        archive.parent.mkdir(parents=True)
        KC.parent.mkdir()
        run(["curl", "--fail", "--location", "--silent", "--show-error", "--proto", "=https", "--retry", "3",
             "--output", archive, KC_URL])
        if sha256(archive) != KC_SHA256:
            sys.exit(f"fixture: {KC_URL} does not have the pinned SHA-256 {KC_SHA256}")
        run(["tar", "-xzf", archive, "-C", KC.parent, "cov-kernel-checker"])


LIST_CONSTANTS = """import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for mod in args do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    for n in data.constNames do IO.println s!"{mod} {n}"
"""


def build():
    """Fixture repo twice (OIDs must agree), then a primary and an independent rebuild per version."""
    repos = SCRATCH / "repos"
    shutil.rmtree(repos, ignore_errors=True)
    repos.mkdir(parents=True)
    runs = [run(["bash", FIXTURE / "build-repo.sh", repos / r], cwd=repos) for r in ("a", "b")]
    if runs[0].stdout != runs[1].stdout:
        sys.exit("fixture: build-repo.sh printed different OIDs on two runs")
    oids = dict(line.split() for line in text(runs[0].stdout).splitlines())
    repo = repos / "a"
    lister = SCRATCH / "probe/ListConstants.lean"
    lister.parent.mkdir(parents=True, exist_ok=True)
    lister.write_text(LIST_CONSTANTS)
    versions = {}
    for n, v in enumerate(VERSIONS, 1):
        commit = oids[f"commit{n}"]
        files = []
        for line in text(run(["git", "-C", repo, "ls-tree", "-r", commit]).stdout).splitlines():
            meta, path = line.split("\t")
            mode, kind, oid = meta.split()
            files.append({"path": path, "mode": mode, "type": kind, "oid": oid})
        builds = {}
        for label, root in (("primary", SCRATCH / v), ("rebuild", SCRATCH / "rebuild" / v)):
            shutil.rmtree(root, ignore_errors=True)
            root.mkdir(parents=True)
            tar = SCRATCH / "tmp" / f"{v}.tar"
            run(["git", "-C", repo, "archive", "--format=tar", "-o", tar, commit])
            run(["tar", "-xf", tar, "-C", root])
            p = run(["lake", "build", "--wfail", "--no-cache"], cwd=root)
            builds[label] = {"command": "lake build --wfail --no-cache", "exit": p.returncode,
                             "seconds": p.seconds, "output": text(p.stdout) + text(p.stderr)}
        consts = {m: [] for m in MODULES}
        out = run(["lake", "env", "lean", "--run", lister, *MODULES], cwd=SCRATCH / v).stdout
        for line in text(out).splitlines():
            module, name = line.split(" ", 1)
            consts[module].append(name)
        if sorted(sum(consts.values(), [])) != sorted(DECLS[v]):
            sys.exit(f"fixture: {v} modules declare {consts}, not exactly the fixture declarations")
        versions[v] = {"commit": commit, "tree": oids[f"tree{n}"],
                       "commitObject": text(run(["git", "-C", repo, "cat-file", "commit", commit]).stdout),
                       "files": files, "builds": builds, "moduleConstants": {m: sorted(c) for m, c in consts.items()}}
    save("build", {"buildRepoOutput": text(runs[0].stdout), "identicalOnSecondRun": True, "versions": versions})


def leanexport(root: Path, decls: list[str], out: Path):
    out.parent.mkdir(parents=True, exist_ok=True)
    with open(out, "wb") as f:
        return run(["lake", "env", "leanexport", "Wiki.Order", "Wiki.Relation", "--", *decls], cwd=root, stdout=f)


def export():
    """Full and per-theorem exports from the primary builds; the rebuilds must export the same bytes."""
    for v in VERSIONS:
        (EXPORTS / f"{v}.ndjson").unlink(missing_ok=True)
        shutil.rmtree(EXPORTS / v, ignore_errors=True)
    again = SCRATCH / "rebuild-exports"
    shutil.rmtree(again, ignore_errors=True)
    files = []
    for v in VERSIONS:
        jobs = [(DECLS[v], Path(f"{v}.ndjson"))] + [([t], Path(v) / f"{short(t)}.ndjson") for t in THEOREMS[v]]
        for decls, out in jobs:
            p = leanexport(SCRATCH / v, decls, EXPORTS / out)
            leanexport(SCRATCH / "rebuild" / v, decls, again / out)
            if (EXPORTS / out).read_bytes() != (again / out).read_bytes():
                sys.exit(f"fixture: {out} differs between two independent builds")
            files.append({"path": rel(EXPORTS / out), "version": v, "requested": decls, "seconds": p.seconds})
    parsed = {f["path"]: Export(FIXTURE / f["path"]) for f in files}
    metas = {e.meta for e in parsed.values()}
    if len(metas) != 1:
        sys.exit(f"fixture: exports disagree on metadata: {metas}")
    digests = {v: {dotted(d["name"]): {"typeAlpha": alpha_digest(d["type"]),
                                       **({"valueAlpha": alpha_digest(d["value"])} if "value" in d else {})}
                   for d in parsed[f"exports/{v}.ndjson"].decls} for v in VERSIONS}
    for f in files:
        exp, full = parsed[f["path"]], parsed[f"exports/{f['version']}.ndjson"]
        data = Path(FIXTURE / f["path"]).read_bytes()
        f.update(sha256=hashlib.sha256(data).hexdigest(), bytes=len(data), lines=data.count(b"\n"), **inspect(exp))
        if not f["onlyFixtureConstants"] or f["levelParams"]:
            sys.exit(f"fixture: {f['path']} uses constants or universe parameters outside the fixture")
        if len(f["requested"]) == 1:  # per-theorem: exactly the theorem and its transitive dependencies
            f["transitiveDependenciesOnly"] = set(f["declarations"]) == closure(full, f["requested"][0]) \
                and f["declarations"][-1] == f["requested"][0]
            if not f["transitiveDependenciesOnly"]:
                sys.exit(f"fixture: {f['path']} declares {f['declarations']}")
        elif f["declarations"] != f["requested"]:
            sys.exit(f"fixture: {f['path']} declares {f['declarations']}")
        for d in exp.decls:  # every export agrees with the full export of its version, up to alpha
            if digests[f["version"]][dotted(d["name"])] != {
                    "typeAlpha": alpha_digest(d["type"]), **({"valueAlpha": alpha_digest(d["value"])} if "value" in d else {})}:
                sys.exit(f"fixture: {f['path']} disagrees with the full export on {dotted(d['name'])}")
    save("export", {"command": "lake env leanexport Wiki.Order Wiki.Relation -- <declarations>",
                    "metaLine": metas.pop(), "reproducible": True, "files": files,
                    "alphaDigests": digests, "alphaEquivalence": observations(parsed)})


def observations(x: dict[str, Export]) -> list[dict]:
    def compare(a_ref: str, b_ref: str) -> dict:
        (pa, na), (pb, nb) = a_ref.split("#"), b_ref.split("#")
        a, b = x[pa].decl(na), x[pb].decl(nb)
        out = {"a": a_ref, "b": b_ref}
        if pa == pb:
            out["sameTypeNode"] = a["typeNode"] == b["typeNode"]
        out["typeBinders"] = [binder_spine(a["type"]), binder_spine(b["type"])]
        out["typeEqualModuloBinderNames"] = alpha(a["type"]) == alpha(b["type"])
        out["typeEqualWithBinderNames"] = a["type"] == b["type"]
        if "value" in a and "value" in b:
            out["valueEqualModuloBinderNames"] = alpha(a["value"]) == alpha(b["value"])
            out["valueEqualWithBinderNames"] = a["value"] == b["value"]
        return out

    lt3, lt3p = O + "le_trans3", O + "le_trans3'"
    pairs = []
    for v in VERSIONS:
        pairs.append((f"exports/{v}.ndjson#{lt3}", f"exports/{v}.ndjson#{lt3p}"))
        pairs.append((f"exports/{v}/le_trans3.ndjson#{lt3}", f"exports/{v}/le_trans3'.ndjson#{lt3p}"))
    for name in (lt3, lt3p, R + "R_swap"):
        pairs.append((f"exports/v1/{short(name)}.ndjson#{name}", f"exports/v2/{short(name)}.ndjson#{name}"))
    pairs.append((f"exports/v1.ndjson#{R}R_symm", f"exports/v2.ndjson#{R}R_symm"))
    for v in VERSIONS:  # v1's R_swap restates the axiom R_symm up to binder names; v2's does not
        pairs.append((f"exports/{v}/R_swap.ndjson#{R}R_swap", f"exports/{v}/R_swap.ndjson#{R}R_symm"))
    return [compare(a, b) for a, b in pairs]


def negatives():
    """Negative cases, written by `write` after it reproduces every lean4export file byte for byte."""
    sources = sorted(EXPORTS.glob("v?.ndjson")) + sorted(EXPORTS.glob("v?/*.ndjson"))
    for path in sources:
        exp = Export(path)
        if write(exp.meta, exp.decls) != path.read_bytes():
            sys.exit(f"fixture: the NDJSON writer does not reproduce {rel(path)}")
    neg = EXPORTS / "negative"
    shutil.rmtree(neg, ignore_errors=True)
    neg.mkdir()
    v1, v2 = Export(EXPORTS / "v1/R_swap.ndjson"), Export(EXPORTS / "v2/R_swap.ndjson")
    witness = v1.decl(R + "R_swap")["value"]
    if alpha(witness) == alpha(v2.decl(R + "R_swap")["value"]):
        sys.exit("fixture: the v1 and v2 R_swap witnesses are alpha-equivalent")
    cases = {"R_swap-v1-witness-v2-theory": (v2, [dict(d, value=witness) if dotted(d["name"]) == R + "R_swap"
                                                   else d for d in v2.decls])}
    lt3 = Export(EXPORTS / "v1/le_trans3.ndjson")
    cases["le_trans3-missing-le_trans"] = (lt3, [d for d in lt3.decls if dotted(d["name"]) != O + "le_trans"])
    full = Export(EXPORTS / "v1.ndjson")
    order = [dotted(d["name"]) for d in full.decls]
    i, j = order.index(O + "le_refl"), order.index(O + "le_trans")
    swapped = list(full.decls)
    swapped[i], swapped[j] = swapped[j], swapped[i]
    cases["le_refl-le_trans-swapped"] = (full, swapped)
    files = []
    for stem, (src, decls) in cases.items():
        out = neg / f"{stem}.ndjson"
        out.write_bytes(write(src.meta, decls))
        expected, construction = NEGATIVES[stem]
        files.append({"path": rel(out), "expected": expected, "construction": construction,
                      "sha256": sha256(out), "bytes": out.stat().st_size,
                      "declarations": [dotted(d["name"]) for d in decls]})
    save("negatives", {"writerReproducesLean4export": [rel(p) for p in sources], "files": files})


def verdict(ok: bool, exit_code: int) -> str:
    return "accepted" if ok and exit_code == 0 else "rejected" if exit_code != 0 else "inconclusive"


def nanoda(checker: str, binary: Path, path: str, permitted: list[str], expected: str) -> dict:
    config = {"export_file_path": str(FIXTURE / path), "use_stdin": False, "permitted_axioms": permitted,
              "unpermitted_axiom_hard_error": True, "nat_extension": False, "string_extension": False,
              "print_axioms": True, "pp_to_stdout": True, "print_success_message": True}
    cfg = SCRATCH / "check" / checker / f"{path.replace('/', '__')}.{len(permitted)}.json"
    cfg.parent.mkdir(parents=True, exist_ok=True)
    cfg.write_text(json.dumps(config, ensure_ascii=False))
    p = run([binary, cfg], check=False)
    out = text(p.stdout)
    m = re.search(r"^Checked (\d+) declarations with no errors$", out, re.M)
    return {"checker": checker, "input": path, "permittedAxioms": "fixture" if permitted else [],
            "expected": expected, "verdict": verdict(bool(m), p.returncode), "exit": p.returncode,
            "seconds": p.seconds, "declarationsChecked": int(m[1]) if m else None,
            "axiomsAdmitted": [line.split()[1] for line in out.splitlines() if line.startswith("axiom ")],
            "stdout": out, "stderr": text(p.stderr)}


def check():
    exports, negs = load("export"), load("negatives")
    inputs = [(f["path"], "accepted") for f in exports["files"]] + [(f["path"], f["expected"]) for f in negs["files"]]
    results = []
    for checker, binary in (("nanoda_bin 0.4.17 (toolchain)", TOOLCHAIN / "bin/nanoda_bin"),
                            ("nanoda_bin 0.4.32 (pinned build)", NANODA_PINNED)):
        results += [nanoda(checker, binary, path, AXIOMS, expected) for path, expected in inputs]
        results.append(nanoda(checker, binary, "exports/v1.ndjson", [], "rejected"))  # control: axiom gate
    for path, expected in inputs:
        p = run(["leanchecker", "--from-export", FIXTURE / path], cwd=SCRATCH, check=False)
        ok = "Lean default kernel accepts the solution" in text(p.stdout)
        results.append({"checker": "leanchecker --from-export", "input": path, "expected": expected,
                        "verdict": verdict(ok, p.returncode), "exit": p.returncode, "seconds": p.seconds,
                        "stdout": text(p.stdout), "stderr": text(p.stderr)})
    modules = SCRATCH / "modules.txt"
    modules.write_text("\n".join(MODULES) + "\n")
    for v in VERSIONS:
        root = SCRATCH / v
        p = run(["lake", "env", "leanchecker", "--verbose", "Wiki"], cwd=root, check=False)
        ok = all(f"replaying {m}" in text(p.stdout).splitlines() for m in MODULES)
        results.append({"checker": "leanchecker (built modules)", "input": f"{v} build: lake env leanchecker --verbose Wiki",
                        "expected": "accepted", "verdict": verdict(ok, p.returncode), "exit": p.returncode,
                        "seconds": p.seconds, "stdout": text(p.stdout), "stderr": text(p.stderr)})
        state = root / ".lake/declaration-replay"
        shutil.rmtree(state, ignore_errors=True)
        p = run([KC, "lean-check", "replay-built", "--fresh", "--jobs", "3", "--project", root, "--modules", modules],
                cwd=root, check=False)
        report = json.loads(text(p.stdout)) if p.returncode == 0 else {}
        traces = [json.loads(line) for m in MODULES
                  for line in (state / "cas" / m.replace(".", "/") / "last-trace.jsonl").read_text().splitlines()] \
            if p.returncode == 0 else []
        checked = sorted(t["name"] for t in traces if t["outcome"] == "checked")
        ok = report.get("status") == "kernel_replayed" and report.get("modules") == len(MODULES) \
            and checked == sorted(DECLS[v]) and len(traces) == len(DECLS[v])
        results.append({"checker": "cov-kernel-checker lean-check replay-built",
                        "input": f"{v} build: --fresh --jobs 3 --project . --modules modules.txt ({', '.join(MODULES)})",
                        "expected": "accepted", "verdict": verdict(ok, p.returncode), "exit": p.returncode,
                        "seconds": p.seconds, "report": report,
                        "declarations": {t["name"]: f"{t['outcome']} ({t['reason']})" for t in traces},
                        "stderr": text(p.stderr)})
    wrong = [f"{r['checker']} on {r['input']}: {r['verdict']}, expected {r['expected']}"
             for r in results if r["verdict"] != r["expected"]]
    save("check", {"results": results, "unexpected": wrong})
    if wrong:
        sys.exit("fixture: unexpected verdicts:\n" + "\n".join(wrong))


def summary():
    b, e, n, c = load("build"), load("export"), load("negatives"), load("check")
    bundled = text(run([TOOLCHAIN / "bin/nanoda_bin", "--help"]).stdout).splitlines()[0]
    doc = {
        "fixture": "P10 wiki fixture: Wiki.Order and Wiki.Relation in two Git revisions (tools/wiki-cas/fixture)",
        "toolchain": {
            "leanToolchain": TOOLCHAIN_NAME,
            "leanVersion": text(run([TOOLCHAIN / "bin/lean", "--version"]).stdout).strip(),
            "commit": text(run([TOOLCHAIN / "bin/lean", "--githash"]).stdout).strip(),
            "sha256": {f: sha256(TOOLCHAIN / f) for f in ("bin/lean", "bin/lake", "bin/leanexport", "bin/leanchecker",
                                                          "bin/nanoda_bin", "lib/lean/libleanshared.so")},
            "bundledNanoda": bundled,
        },
        "repo": {"script": "build-repo.sh", "objectFormat": "sha1", "identicalOnSecondRun": b["identicalOnSecondRun"],
                 "output": b["buildRepoOutput"],
                 "commits": {v: {k: b["versions"][v][k] for k in ("commit", "tree", "commitObject", "files")}
                             for v in VERSIONS}},
        "builds": {v: {"moduleConstants": b["versions"][v]["moduleConstants"], **b["versions"][v]["builds"]}
                   for v in VERSIONS},
        "declarations": DECLS, "axioms": AXIOMS, "theorems": THEOREMS,
        "exports": {k: e[k] for k in ("command", "metaLine", "reproducible", "files")},
        "alphaEquivalence": e["alphaEquivalence"],
        "alphaDigests": {"definition": "sha256 of compact JSON of the term with binder names and binder info erased",
                         **e["alphaDigests"]},
        "negatives": n,
        "checkers": {
            "nanoda_bin 0.4.17 (toolchain)": {"path": "<toolchain>/bin/nanoda_bin", "version": bundled,
                                              "sha256": sha256(TOOLCHAIN / "bin/nanoda_bin")},
            "nanoda_bin 0.4.32 (pinned build)": {
                "repository": NANODA_REPO, "revision": NANODA_REV, "license": "Apache-2.0",
                "version": text(run([NANODA_PINNED, "--help"]).stdout).splitlines()[0],
                "build": "cargo build --release --locked --bin nanoda_bin",
                "rustc": text(run(["rustc", "--version"]).stdout).strip(),
                "cargoLockSha256": sha256(NANODA_SRC / "Cargo.lock"), "sha256": sha256(NANODA_PINNED)},
            "nanodaConfig": {"permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
                             "nat_extension": False, "string_extension": False, "print_axioms": True,
                             "pp_to_stdout": True, "print_success_message": True},
            "leanchecker": {"path": "<toolchain>/bin/leanchecker", "sha256": sha256(TOOLCHAIN / "bin/leanchecker")},
            "cov-kernel-checker": {"release": f"kernel-checker-{KC_REV}", "revision": KC_REV, "url": KC_URL,
                                   "archiveSha256": KC_SHA256, "archiveVerified": sha256(KC.parent.parent / "download/archive.tar.gz") == KC_SHA256,
                                   "sha256": sha256(KC), "version": text(run([KC, "--version"]).stdout).strip()},
        },
        "verdicts": c["results"],
        "unexpectedVerdicts": c["unexpected"],
    }
    body = json.dumps(doc, indent=2, ensure_ascii=False) + "\n"
    (FIXTURE / "expected.json").write_text(body)
    SUMMARY.parent.mkdir(parents=True, exist_ok=True)
    SUMMARY.write_text(body)


STEPS = {"tools": tools, "build": build, "export": export, "negatives": negatives, "check": check, "summary": summary}

if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in [*STEPS, "all"]:
        sys.exit(f"usage: {sys.argv[0]} {'|'.join([*STEPS, 'all'])}")
    for d in ("tmp", "cache"):
        (SCRATCH / d).mkdir(parents=True, exist_ok=True)
    for step in STEPS if sys.argv[1] == "all" else [sys.argv[1]]:
        print(f"fixture: {step}", file=sys.stderr)
        STEPS[step]()
