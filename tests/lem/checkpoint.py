#!/usr/bin/env python3
"""Replay complete pinned Lem files and manual displays using two Standard profiles.

Run from the checkout with python3 -B tests/lem/checkpoint.py --out /tmp/live.json.
The compiler, parser and build prerequisites are those of tests/lem/coverage.py.
Pass a schema 3 coverage report to --baseline to compare with its executable
and logical profiles. The mathematical profile adds description and collections.
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import tempfile

import example_adapters
from check import HERE, REV, URL, checkout, run
from coverage import (
    MANUAL_SHA, OPEN_LEMMAS, TARGETS, check_jobs, check_structural, compiled_libraries,
    driver_environment, inputs, reference, scalar_bindings,
)

POLICIES = {"standard": "standard", "mathematical": "logical"}
EXECUTABLE = {"assert_extra", "bool", "debug"}
REQUIRED = {
    "standard": EXECUTABLE,
    "mathematical": EXECUTABLE | {
        "basic_classes", "either", "function", "function_extra", "list", "maybe", "maybe_extra",
        "map", "map_extra", "num", "num_extra", "pervasives", "relation", "set", "set_helpers",
        "show", "sorting", "string", "tuple", "word",
    },
}
BITWISE = "examples/ppcmem-model/bitwiseCompatibility.lem"
# Require the upstream environment even when its backend printer fails.
# Counts are for the original root, independent of jobs in its imports.
TEST_JOBS = {
    "tests/backends/classes2.lem": 11,
    "tests/backends/classes3.lem": 4,
    "tests/backends/coq_exps_test.lem": 28,
    "tests/backends/indreln2.lem": 3,
    "tests/backends/pats.lem": 9,
    "tests/backends/types.lem": 17,
    "tests/ident_backend/basic_type.lem": 25,
    "tests/ident_backend/basic_typedefs.lem": 23,
    "tests/ident_backend/identifiers.lem": 16,
}
OUT10 = "tests/backends/textests/out10.lem"
REFUTATIONS = {
    OUT10: "totalSelector",
    "tests/backends/coq_backend_skips.lem": "fullArrow",
    "tests/backends/coq_test.lem": "emptyMutual",
}
# Additional root-only interpretations, strict guard line and required
# completed root job count. No point interpretation contributes to supplied-ok.
ROWS = ["matchPoint", "parameterPoint", "functionPoint"]
COMPLETIONS = {
    "tests/backends/exps.lem": (["parameterPoint"], 114, 89),
    "tests/backends/pats3.lem": (ROWS, 79, 64),
    "tests/ident_backend/basic_exprs.lem": (ROWS, 28, 72),
    "tests/ident_backend/do_notation.lem": (["doPoint"], 50, 9),
}
POSITIVE_TESTS = TEST_JOBS.keys() | COMPLETIONS.keys() | REFUTATIONS.keys()
CLIENTS = {BITWISE, *TEST_JOBS}


def replay_groups(libraries, examples, tests):
    """CLI subsets keep every library. The same filter applies to a supplied baseline."""
    if sum((libraries, examples, tests)) > 1:
        raise ValueError("conflicting checkpoint scopes")
    if libraries:
        return {"library"}
    if examples:
        return {"library", "examples"}
    if tests:
        return {"library", "tests"}
    return {"library", "examples", "tests", "manual", "context"}


def selection(src, work, jobs, *, libraries=False, examples=False, tests=False):
    """Keep all genuine library/example inputs, including compiler rejections."""
    groups = replay_groups(libraries, examples, tests)
    sources = {p: x for p, x in inputs(src, work).items() if x["group"] in groups}
    pairs = [(p, t) for p in sources for t in TARGETS]
    with ThreadPoolExecutor(jobs) as pool:
        results = pool.map(lambda x: reference(src, *x), pairs)
        refs = dict(zip(pairs, results, strict=True))
    # Positive means checked for at least one selection. Report emitter
    # failures and disagreements between selections independently.
    omitted = {p: {t: refs[p, t][0]["phase"] for t in TARGETS} for p, x in sources.items()
               if x["group"] == "tests" and all(refs[p, t][0]["phase"] != "checked" for t in TARGETS)}
    return {p: x for p, x in sources.items() if p not in omitted}, refs, omitted


def selects(decl, target):
    """Read target selectors in the pinned parser's AST for the two HOL backends."""
    node, = decl.values()
    if "value" in decl:
        value = node["defn"]
        node, = value.values()
        # Lem transformations cannot have an explicit set of targets.
        if "transform" in value:
            return node["targets"] == "all"
    elif "directive" in decl:
        node, = node["decl"].values()
    if "target" in node:
        return node["target"] == target
    ts = node.get("targets", "all")
    if ts in ("all", "nonExec"):
        return True
    if "only" in ts:
        return target in ts["only"]["ts"]
    return target not in ts["except"]["ts"]


def check_projection(row, ast, target):
    """Check the named parse's activity and obligation inventory independently of the linker."""
    path = row["path"]
    data = row[target]
    indices = [i for i, decl in enumerate(ast) if selects(decl, target)]
    actions = sum("modules" in ast[i] for i in indices)
    if data.get("participation") != dict(active=indices, declarations=len(ast), moduleActions=actions):
        raise SystemExit(f"selection differs from the projected AST for {path} on {target}")

    if path.startswith("examples/"):
        # Indices of source declarations, before any jobs are installed.
        # A recursive or relation group counts once, even with multiple members.
        sites = defaultdict(list)
        for i in indices:
            d = ast[i]
            kind, = d
            if kind == "value":
                binding, = d[kind]["defn"]
                kind = "value." + binding
            sites[kind].append(i)
        data["selectedSites"] = dict(sites)
        if "whole" in data:
            example_adapters.project_whole(row, target, ast, indices)
        if "adapted" in data:
            data["selectedNames"] = [list(n) for n in example_adapters.names(ast, indices)]

    def obligations(decls, scope):
        for d in decls:
            if not selects(d, target):
                continue
            if "moduleDef" in d:
                mod = d["moduleDef"]
                yield from obligations(mod["defs"], scope + [mod["name"]])
            elif "claim" in d:
                c = d["claim"]
                yield ("assert" if c["kind"] == "assertion" else c["kind"], scope + [c["name"]])
            elif "backendModules" in d:
                for name in d["backendModules"]["names"]:
                    yield ("backendImport", scope + [name])

    recorded = [(s["kind"], s["scope"] + s["name"]) for s in data["inventory"]
                if s["kind"] in ("assert", "lemma", "theorem", "backendImport")]
    stem = Path(path).stem
    if recorded != list(obligations(ast, [stem[0].upper() + stem[1:]])):
        raise SystemExit(f"claims or theory imports differ from the projected AST for {path} on {target}")


def ast_hashes(src, paths, *, records=None):
    """Compare the entire location-free syntax tree, before target selection."""
    files = [src / p for p in paths]
    cases, *trees = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "--run", HERE / "Compare.lean", *files).splitlines()
    trees = trees[sum(map(len, json.loads(cases))):]  # skip Compare's local fixtures
    oracle = run(src / "src/reference.native", *files).splitlines()
    hashes = {}
    for path, actual, expected in zip(paths, trees, oracle, strict=True):
        ast = json.loads(actual)
        if ast != json.loads(expected):
            raise SystemExit(f"projected AST differs from compiler for {path}")
        if ast is None:
            hashes[path] = None
        else:
            if records is not None:
                for target in TARGETS:
                    check_projection(records[path], ast, target)
            body = json.dumps(ast, sort_keys=True, separators=(",", ":")).encode()
            hashes[path] = {"sha256": sha256(body).hexdigest(), "declarations": len(ast)}
    return hashes


def classify(row, target):
    """Classify the root itself, independently of the link or imported jobs."""
    participation = row[target].get("participation")
    if row["ast"] is None:
        if participation is not None or row[target]["upstream"]["phase"] == "checked":
            raise SystemExit(f"missing syntax tree for {row['path']}")
        return "parse-error"
    if participation is None:
        raise SystemExit(f"missing named parse for {row['path']}")
    n = row["ast"]["declarations"]
    active = participation["active"]
    if (participation["declarations"] != n or active != sorted(set(active))
            or any(i < 0 or i >= n for i in active) or participation["moduleActions"] > len(active)):
        raise SystemExit(f"inconsistent source indices for {row['path']} on {target}")
    if not active:
        return "inactive"
    return "scope-only" if len(active) == participation["moduleActions"] else "active"


def eq_binder(index, param):
    """The two comparisons and Boolean tail of Basic_classes.Eq."""
    cmp = f"('{param} -> '{param} -> bool)"
    return [f"#dictionary:13:Basic_classes2:Eq:{index}", f"({cmp} * ({cmp} * bool))"]


def check_displays(row, target):
    """Keep root participation, reference typechecking and target jobs distinct."""
    if row["group"] not in ("manual", "context"):
        return
    path = row["path"]
    data = row[target]
    blocks = tuple(row["blocks"])
    ref = data["upstream"]
    label = f"{path} on {target}"
    # The standalone recursive field is well-formed. The longer example
    # has a separate upstream error (unbound setCompareBy).
    if blocks in ((48,), (11, 48, 49, 50)):
        standalone = blocks == (48,)
        if (ref["phase"] == "checked") != standalone:
            raise SystemExit(f"unexpected compiler decision in {label}")
        line = 2 if standalone else 3
        for mode in POLICIES:
            r = data[mode]
            if ((r["phase"], r.get("file"), r.get("line"), r.get("column")) != ("prepare", path, line, 13)
                    or "no injective constructor" not in r.get("message", "")):
                raise SystemExit(f"lost full-set obstruction in {label} with {mode}")
        return
    if blocks == (43,):
        if path != "manual/display43.lem" or ref["phase"] != "checked" or not ref["emitted"]:
            raise SystemExit(f"changed opaque declaration in {label}")
        for mode in POLICIES:
            r = data[mode]
            if ((r["phase"], r.get("file"), r.get("line"), r.get("column")) != ("link", path, 1, 6)
                    or "opaque" not in r.get("message", "")):
                raise SystemExit(f"expected an unsupplied map family in {label} with {mode}")
        if "supplied" in data:
            r = data["supplied"]
            line, token = (4, "fmap") if target == "hol" else (3, "Map.map")
            if (r["phase"] != "ok" or r["rootJobs"] != 2 or r["typePrinters"] != [token]
                    or len(r["installations"]) != 2):
                raise SystemExit(f"missing opaque map declaration or printer in {label}")
            a, b = r["installations"]
            if (any(s["file"] != path or s["scope"] != ["Display43"] or s["values"] for s in (a, b))
                    or a["line"] != 1 or a["foreign"] or a["types"] != ["map"] or a["typeBindings"] != ["map"]
                    or b["line"] != line or not b["foreign"] or b["types"] or b["subjects"] != [["Display43", "map"]]):
                raise SystemExit(f"incorrect qualified map publication in {label}")
        return
    if ref["phase"] != "checked":
        for mode in (*POLICIES, "supplied"):
            r = data.get(mode, {})
            if r.get("phase") == "ok" and (r["rootJobs"] or data["selection"] == "active"):
                raise SystemExit(f"active link of reference-rejected display {label} with {mode}")
        return
    r = data.get("supplied", data["mathematical"])
    if blocks == (12,) and "supplied" not in data and r["phase"] != "ok":
        return  # Pervasives_extra needs the extra library interpretations.
    if r["phase"] != "ok" or (r["rootJobs"] > 0) != (data["selection"] == "active"):
        raise SystemExit(f"incomplete manual link in {label}: {status(r)}")
    if blocks == (11, 20, 21):
        sites = [(s["line"], s["values"], s["foreign"]) for s in r["installations"] if s["file"] == path]
        if r["rootJobs"] != 3 or sites != [(2, ["even", "odd"], False), (6, [], False), (7, [], False)]:
            raise SystemExit(f"lost recursive group or termination declarations in {label}")
    if blocks == (11, 8):
        claims = [c for c in r["openClaims"] if c["file"] == path]
        if (r["rootJobs"] != 1 or len(claims) != 1 or claims[0]["key"] != ["Display11_8", "unzip_zip"]
                or claims[0]["kind"] != "lemma" or claims[0]["line"] != 3
                or len(claims[0]["params"]) != 2 or len(set(claims[0]["params"])) != 2):
            raise SystemExit(f"expected the open two-parameter unzip_zip lemma in {label}")
        a, b = claims[0]["params"]
        if claims[0]["binders"] != [eq_binder(0, a), eq_binder(1, b), ["l1", "list '" + a], ["l2", "list '" + b]]:
            raise SystemExit(f"incorrect dictionary or list inputs for unzip_zip in {label}")


def check_manual_import(row, target):
    """The other selection must have no jobs. A theory import has no source bindings."""
    sites = {"manual/display7.lem": ("isabelle", "$LIB_DIR/Lem"),
             "manual/display41.lem": ("hol", "set_relationTheory")}
    if row["path"] not in sites:
        return
    dst, name = sites[row["path"]]
    data = row[target]
    expected = [[name]] if dst == target else []
    if [s["name"] for s in data["inventory"] if s["kind"] == "backendImport"] != expected:
        raise SystemExit(f"unexpected theory import for {row['path']} on {target}")
    for mode in POLICIES:
        result = data[mode]
        if (result["phase"] != "ok" or result["jobs"] != len(expected)
                or len(result["installations"]) != len(expected)):
            raise SystemExit(f"incomplete theory import for {row['path']} on {target}")
        for site in result["installations"]:
            # A theory obligation contains just its source coordinates and
            # metadata. All other publication fields must be empty.
            allowed = {"file", "line", "scope", "foreign", "metadata"}
            if (site["file"] != row["path"] or site["line"] != 1 or not site["foreign"]
                    or site["scope"] != [Path(row["path"]).stem.capitalize()]
                    or site["metadata"] != ["backend imports"]
                    or any(v for k, v in site.items() if k not in allowed)):
                raise SystemExit(f"unexpected theory publication in {row['path']} on {target}")


def check_library(row, target):
    """Preserve the measured full links and allow further gains on either profile."""
    path = row["path"]
    if row["group"] != "library":
        return
    for mode, names in REQUIRED.items():
        outcome = row[target][mode]
        required = Path(path).stem in names or (
            mode == "mathematical" and target == "isabelle" and path == "library/set_extra.lem")
        if required and (outcome["phase"] != "ok" or outcome["rootJobs"] == 0):
            raise SystemExit(f"lost {mode} link of {path} on {target}: {status(outcome)}")
    result = row[target]["mathematical"]
    if path in OPEN_LEMMAS:
        check_structural(path, result, target)
    if path not in ("library/num.lem", "library/set_helpers.lem", "library/function_extra.lem"):
        return
    sites = [s for s in result["installations"] if s["file"] == path]
    publications = [(s["line"], key) for s in sites if not s["foreign"] for key in s["values"]]
    if path == "library/num.lem":
        expected = [(367, "gen_pow_aux"), (1506, "rationalPowInteger"), (1687, "realPowInteger")]
        assertions = [c for c in result["closedClaims"] if c["file"] == path and c["kind"] == "assert"]
        if (row["ast"]["declarations"] != 1428 or len(assertions) != 367
                or any(publications.count(site) != 1 for site in expected)):
            raise SystemExit(f"incomplete original Num on {target}")
    elif path == "library/function_extra.lem":
        expected = [5, 37] if target == "hol" else [6, 39]
        foreign = [s["line"] for s in sites if s["foreign"]]
        assertions = [c for c in result["closedClaims"] if c["file"] == path and c["kind"] == "assert"]
        opened = [c for c in result["openClaims"] if c["file"] == path]
        if publications != [(36, "THE")] or foreign != expected or len(assertions) != 12 or len(opened) != 1:
            raise SystemExit(f"incomplete original Function_extra on {target}")
        lemma, = opened
        if (lemma["key"] != ["Function_extra", "THE_spec"] or lemma["kind"] != "lemma"
                or len(lemma["params"]) != 1 or lemma["line"] != 41):
            raise SystemExit(f"missing polymorphic THE_spec on {target}")
        if lemma["binders"] != [eq_binder(0, lemma["params"][0])]:
            raise SystemExit(f"incorrect Eq input for THE_spec on {target}")
        if result.get("theSpecValidated") is not True:
            raise SystemExit(f"no certificate for the original THE_spec on {target}")
    else:
        foreign = [s["line"] for s in sites if s["foreign"]]
        if publications != [(34, "fold")] or foreign != [37 if target == "hol" else 38]:
            raise SystemExit(f"missing Set_helpers.fold or its foreign printer on {target}")


def status(result):
    return {k: result[k] for k in ("phase", "file", "line", "column", "message", "rootJobs") if k in result}


def check_list_claims(result, label):
    """The refuted update law is a closed Nat lemma. Closure alone cannot establish truth."""
    path = "library/list.lem"
    closed = [c for c in result["closedClaims"] if c["file"] == path]
    opened = [c for c in result["openClaims"] if c["file"] == path]
    lemmas = [(c["key"], c["line"]) for c in closed if c["kind"] == "lemma"]
    if (Counter(c["kind"] for c in closed) != {"assert": 136, "lemma": 1}
            or lemmas != [(["List", "list_update_index"], 786)]
            or Counter(c["kind"] for c in opened) != {"lemma": 37}):
        raise SystemExit(f"changed List obligations in {label}")


def check_primitives(path, data, printed, catalog):
    """Match the original signatures, then distinguish value sites from printer obligations."""
    bindings = scalar_bindings(path, data, printed, catalog)
    if len(bindings) != (34 if path == "library/num.lem" else 3):
        raise SystemExit(f"incomplete scalar catalogue for {path}")
    data["scalarBindings"] = bindings
    for mode in POLICIES:
        if data[mode]["phase"] == "ok":
            check_bindings(path, data[mode], bindings, mode)


def check_bindings(path, result, bindings, mode):
    sites = [s for s in result["installations"] if s["file"] == path]
    stem = Path(path).stem
    scope = [stem[0].upper() + stem[1:]]
    for name, signature in bindings.items():
        values = [(s["line"], s["scope"], s["foreign"]) for s in sites for k in s["values"] if k == name]
        printers = [(s["scope"], s["foreign"], s["values"]) for s in sites
                    if s["line"] == signature["representation"]]
        if values != [(signature["val"], scope, False)] or printers != [(scope, True, [])]:
            raise SystemExit(f"missing or conflated declaration and printer for {path} {name} ({mode})")


def check_extra_sites(row, target, by_path, mode="supplied"):
    data = row[target]
    result = data[mode]
    sites = result["installations"]
    if "unfoldr" in data["supplies"]:
        # The checked implementation is at the recursive body following the val.
        values = [(s["line"], s["scope"], s["foreign"]) for s in sites if s["file"] == "library/list_extra.lem"
                  for name in s["values"] if name == "unfoldr"]
        if values != [(162, ["List_extra"], False)]:
            raise SystemExit(f"missing guarded unfoldr in {row['path']} on {target}")
    if "orderedARB" in data["supplies"]:
        check_bindings("library/set_extra.lem", result, {"toOrderedListBy": {"val": 106, "representation": 108}},
                       mode)
    if "widths" in data["supplies"]:
        path = "library/machine_word.lem"
        widths = [(s["line"], s["name"][0]) for s in by_path[path][target]["inventory"]
                  if s["kind"] == "opaque" and s["name"][0].startswith("ty")]
        actual = [(s["line"], name) for s in sites if s["file"] == path and s["scope"] == ["Machine_word"]
                  and not s["foreign"] for name in s["types"] if name.startswith("ty")]
        if len(widths) != 312 or actual != widths:
            raise SystemExit(f"missing declared widths in {row['path']} on {target}")


def check_test_selection(rows, omitted):
    """Keep reference acceptance, emission and source participation independent of link policy."""
    roots = {r["path"]: r for r in rows if r["group"] == "tests"}
    if roots.keys() != POSITIVE_TESTS:
        raise SystemExit(f"changed positive test inputs: {sorted(roots.keys() ^ POSITIVE_TESTS)}")
    if len(omitted) != 17:
        raise SystemExit(f"expected 17 reference-negative tests, found {len(omitted)}")
    if (any(r["ast"] is None for r in roots.values())
            or sum(r["ast"]["declarations"] for r in roots.values()) != 415):
        raise SystemExit("incomplete pinned test declarations")
    for t in TARGETS:
        no_output = {OUT10, "tests/ident_backend/basic_exprs.lem"}
        if t == "hol":
            no_output.add("tests/ident_backend/basic_type.lem")
        for path, row in roots.items():
            data = row[t]
            ref = data["upstream"]
            if ref["phase"] != "checked" or ref["emitted"] != (path not in no_output):
                raise SystemExit(f"changed reference result for {path} on {t}")
            excluded = set(range(row["ast"]["declarations"])) - set(data["participation"]["active"])
            expected = ({5} if t == "hol" else {3, 5}) if path == "tests/backends/classes3.lem" else set()
            if excluded != expected:
                raise SystemExit(f"changed inactive declarations in {path} on {t}")


def check_test(row, target, result):
    """Check the target-visible jobs of intact tests under the common supplies."""
    path = row["path"]
    if path in TEST_JOBS and (result["phase"] != "ok" or result["rootJobs"] != TEST_JOBS[path]):
        raise SystemExit(f"lost root jobs in {path} on {target}: {status(result)}")
    if result["phase"] != "ok":
        if result["file"] != path:
            raise SystemExit(f"import failure in {path} on {target}: {status(result)}")
        return
    if path in REFUTATIONS:
        raise SystemExit(f"unexpected strict link of a refuted obligation in {path} on {target}")
    if not result["separated"]:
        raise SystemExit(f"runtime binding at a type-only key in {path} on {target}")
    stem = Path(path).stem
    owner = stem[0].upper() + stem[1:]
    sites = [s for s in result["installations"] if s["file"] == path]
    defs = [k[1:] for k in result["definitions"] if k[0] == owner]
    if path == "tests/backends/classes2.lem":
        values = {s["line"]: s["values"] for s in sites if s["values"]}
        if ([s["line"] for s in sites] != [3, 8, 13, 18, 22, 27, 32, 33, 35, 39, 41]
                or values != {3: ["to_num"], 18: ["Leaf", "Node"], 22: ["to_num_bintree"],
                              32: ["My_pair"], 33: ["to_num_my_pair"], 39: ["My_pair2"]}
                or sites[4]["metadata"] != ["#qualified:to_num_bintree"]
                or any(s["scope"] != [owner] or s["foreign"] for s in sites)):
            raise SystemExit(f"incorrect Classes2 binary fold or instance sites on {target}")
    if path == "tests/ident_backend/basic_type.lem":
        ordinary = [1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 12, 13, 16, 17]
        families = ["D", "E", "F", "test11", "test14", "test15", "test18", "test19"]
        if (defs != [[f"test{i}"] for i in ordinary]
                or [f for s in sites for f in s["families"]] != families
                or [s["line"] for s in sites] != [3, 5, 7, 9, 11, 13, 35, 41, 43, 49, 51]):
            raise SystemExit(f"incorrect Basic_type definitions or numeric families on {target}")
    if path == "tests/ident_backend/basic_typedefs.lem":
        # The mixed job contains one alias (t25), an abstract type (t24)
        # and the constructor C17 that takes a single t25 t24 payload.
        lines = [3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 35, 36, 38, 39, 41, 42, 44, 45, 48, 49, 51]
        groups = [[i] for i in [27, 2, 3, 28, 13, 14, 15, 29, 30, 31, 32]]
        groups += [[1, 12, 4, 5, 6, 24, 25, 26]]
        groups += [[i] for i in [7, 8, 10, 11, 16, 17, 18, 19, 20, 21]] + [[22, 23]]
        aliases = {2, 3, 7, 8, 25, 27, 28, 30, 31, 32}
        ctors = {16: [*range(1, 11), 17], 38: [11], 39: [12], 41: [13], 42: [14], 48: [15], 49: [16]}
        if (defs or [s["line"] for s in sites] != lines or not result.get("opaqueHeads")
                or result.get("typedefClient") != {"trip": [7, 11], "width": True, "separated": True}):
            raise SystemExit(f"lost Basic_typedefs publication or downstream client on {target}")
        for s, indices in zip(sites, groups):
            names = [f"C{i}" for i in ctors.get(s["line"], [])]
            if (s["scope"] != [owner] or s["foreign"] or s["values"] != names or s["constructors"] != names
                    or s["typeBindings"] != [f"t{i}" for i in indices]
                    or s["types"] != [f"t{i}" for i in indices if i not in aliases]):
                raise SystemExit(f"changed Basic_typedefs type group at line {s['line']} on {target}")
    if path == "tests/backends/indreln2.lem" and [s["values"] for s in sites] != [["Z", "S"], ["add"], ["mul"]]:
        raise SystemExit(f"missing original relation declarations on {target}")
    if path == "tests/backends/pats.lem":
        if defs != [[f"test{i}"] for i in range(1, 9)] or [s["constructors"] for s in sites] != [["C1", "C2", "C3"]]:
            raise SystemExit(f"missing pattern examples on {target}")
    if path == "tests/backends/coq_exps_test.lem":
        # The empty display at line 50 has a SetType dictionary.
        # Its saved definition is a qualified installation.
        names = "b c d e f g h i j k l m n o p q u v x y z test68 test69 test70".split()
        installed = [(s["line"], s["types"], s["values"]) for s in sites]
        expected = [(6, ["T1"], ["C1", "C2", "C3"]), (8, ["T2"], ["C4"]), (36, ["T3"], []), (50, [], ["aa"])]
        if (defs != [[n] for n in names] or installed != expected or sites[-1]["metadata"] != ["#qualified:aa"]
                or any(s["scope"] != [owner] or s["foreign"] for s in sites)):
            raise SystemExit(f"missing original Coq_exps_test bindings on {target}")
    if path != "tests/backends/classes3.lem":
        return
    methods = [(s["line"], s["values"]) for s in sites if s["values"]]
    hidden = [(s["line"], s["unavailable"]["name"], s["unavailable"]["type"])
              for s in sites if s["unavailable"]]
    hol = target == "hol"
    inactive = ([] if hol else [(10, "inst_hol", "bool -> nat")]) + [(13, "inst_coq", "bool -> nat")]
    if (methods != [(3, ["method_all", "method_hol" if hol else "method_isa"])]
            or hidden != inactive or defs != ([["inst_hol"]] if hol else [])
            or [s["line"] for s in sites] != [3, *(line for line, _, _ in inactive), 16]
            or any(s["scope"] != ["Classes3"] or s["foreign"] for s in sites)):
        raise SystemExit(f"incorrect Classes3 method projection or inactive declarations on {target}")


def check_completion(row, target):
    """Each point interpretation has a strict control on the same unmodified closure."""
    path, data = row["path"], row[target]
    policies, line, jobs = COMPLETIONS[path]
    strict, completed = data["supplied"], data["completed"]
    message = "do pattern requires coverage" if "doPoint" in policies else "pattern coverage unproved"
    if (strict["phase"] != "link" or strict["file"] != path
            or strict["line"] != line or strict["message"] != message):
        raise SystemExit(f"lost strict coverage guard in {path} on {target}: {status(strict)}")
    check_test(row, target, completed)
    if completed["phase"] != "ok" or completed["rootJobs"] != jobs:
        raise SystemExit(f"lost opt-in link of {path} on {target}: {status(completed)}")
    if path == "tests/backends/pats3.lem":
        keys = [k[1:] for k in completed["definitions"] if k[0] == "Pats3"]
        sites = [s for s in completed["installations"] if s["file"] == path]
        # Three type declarations and four recursive jobs. The last installs two
        # functions from interleaved clauses. test46 is an inline installation.
        indices = [*range(1, 41), *range(47, 62)]
        installed = [(s["line"], s["types"], s["values"]) for s in sites]
        expected = [(164, ["t1"], ["C1", "C2", "C3"]), (182, ["t2"], ["CC1", "CC2", "CC3"]),
                    (226, [], ["test41"]), (227, [], ["test42"]), (228, [], ["test43"]),
                    (230, [], ["test44", "test45"]), (238, [], ["test46"]), (249, ["t3"], [])]
        if (keys != [[f"test{i}"] for i in indices] + [["test61a"]] or installed != expected
                or sites[-1]["metadata"] != ["f1", "f2"]
                or any(s["scope"] != ["Pats3"] or s["foreign"] for s in sites)):
            raise SystemExit(f"lost Pats3 definitions or recursive clauses on {target}")
        points = [0, 3, 4, 5, 28, 29, 30, 31, 39, 40, 41, 49, 50, 51]

        def label(x):
            if x in (4, 29, 30, 40):
                return f"x = {x}"
            if x < 30:
                return "x <> 4 && x <> 29 && x < 30"
            return "x <> 40 && 31 <= x < 50" if x < 50 else "50 <= x"

        if completed.get("offsetSamples") != [[x, [label(x), label(x)]] for x in points]:
            raise SystemExit(f"lost distinct Pats3 offset schemes or first-matching rows on {target}")
    if path == "tests/ident_backend/basic_exprs.lem":
        keys = [k[1:] for k in completed["definitions"] if k[0] == "Basic_exprs"]
        # test63 and test64 are interleaved. The vector block 67–82 is a comment.
        indices = [*range(1, 33), 63, *range(33, 48), 64, 52, *range(54, 63), 65, 66, 83]
        # The four comprehension bindings and the empty display have dictionaries.
        # They must each have an original installation and no ordinary definition.
        sites = [s for s in completed["installations"] if s["file"] == path]
        qualified = ["test48", "test49", "test50", "test51", "test53"]
        if ([s["line"] for s in sites] != [4, 5, 6, 86, 87, 88, 89, 92]
                or any(s["scope"] != ["Basic_exprs"] or s["foreign"] for s in sites)
                or any(s["values"] != [name] or s["metadata"] != ["#qualified:" + name]
                       or s["families"] or s["unavailable"] for s, name in zip(sites[3:], qualified, strict=True))):
            raise SystemExit(f"changed Basic_exprs qualified set bindings on {target}")
        if (keys != [["M", "v"], ["f"]] + [[f"test{i}"] for i in indices]
                or completed.get("test58BoolArity") != 1):
            raise SystemExit(f"lost Basic_exprs partial rows, local functions or quantified Boolean on {target}")
    if path == "tests/backends/exps.lem":
        for name in ["test67a", "test81"]:
            if ["Exps", name] not in completed["definitions"]:
                raise SystemExit(f"missing original Exps.{name} on {target}")
    if path == "tests/ident_backend/do_notation.lem":
        names = [k[1:] for k in completed["definitions"] if k[0] == "Do_notation"]
        if names != [["M", "return"], ["M", "bind"]] + [[f"test{i}"] for i in range(1, 7)]:
            raise SystemExit(f"missing original do blocks on {target}")


def check_configured(row, target):
    """Protect positive library links and the covered original clients."""
    path, data = row["path"], row[target]
    result = data.get("supplied", data["mathematical"])
    if row["group"] == "tests":
        check_test(row, target, result)
    if path == "library/transform.lem":
        # The OCaml compiler and both selections reject the original unbound alias.
        if (data["upstream"]["phase"] != "type" or "find_non_pure" not in data["upstream"]["message"]
                or result["phase"] != "link" or result["file"] != path or result["line"] != 213
                or "find_non_pure" not in result["message"]):
            raise SystemExit(f"changed rejection of original Transform on {target}")
    elif row["group"] == "library" or path in CLIENTS:
        if data["upstream"]["phase"] != "checked" or result["phase"] != "ok" or result["rootJobs"] == 0:
            raise SystemExit(f"lost configured link of {path} on {target}: {status(result)}")


def check_examples(rows):
    """The pin has 12 real example roots, including seven rejected HOL4 closures."""
    roots = [r for r in rows if r["group"] == "examples"]
    cmm = "examples/cpp/cmm.lem"
    value = "examples/ppcmem-model/machineDefValue.lem"
    if (len(roots) != 12 or any(r["ast"] is None for r in roots)
            or sum(r["ast"]["declarations"] for r in roots) != 902
            or sum(value in r["closure"] for r in roots) != 7):
        raise SystemExit("incomplete pinned example closures")
    for row in roots:
        path = row["path"]
        for target in TARGETS:
            data = row[target]
            ref = data["upstream"]
            if target == "hol" and value in row["closure"]:
                ok = ref["phase"] == "type" and "unbound variable for targets {hol}: lxor" in ref["message"]
            elif target == "isabelle" and path == cmm:
                ok = (ref["phase"] == "checked" and not ref["emitted"]
                      and "unrestricted set comprehension" in ref["message"])
            else:
                ok = ref["phase"] == "checked" and ref["emitted"]
            if not ok:
                raise SystemExit(f"changed reference result for {path} on {target}")
            if len(data["selectedSites"].get("claim", [])) != (15 if path == cmm else 0):
                raise SystemExit(f"changed selected example claims for {path} on {target}")


def check_bitwise(result, target, inventory, *, recovered=False):
    specs = {s["name"][0]: s["line"] for s in inventory if s["kind"] == "valWithoutBody"}
    printers = {s["name"][0]: s["line"] for s in inventory if s["kind"] == "termRep"}
    sites = [s for s in result["installations"] if s["file"] == BITWISE]
    if set(specs) != {"land", "lor", "lxor", "lnot", "lsl", "lsr", "asr"}:
        raise SystemExit("incomplete bitwise specifications")
    unavailable = [(s["line"], s["scope"], s["unavailable"]["name"], s["unavailable"]["type"])
                   for s in sites if s["unavailable"]]
    if target == "hol":
        expected = [(line, ["BitwiseCompatibility"], k, " -> ".join(["Num.int32"] * (2 if k == "lnot" else 3)))
                    for k, line in specs.items() if not recovered or k not in example_adapters.RECOVERED]
        supplied = [(s["line"], s["scope"], s["values"]) for s in sites if s["values"]]
        allowed = [(specs[k], ["BitwiseCompatibility"], [k]) for k in example_adapters.RECOVERED] if recovered else []
        if printers or unavailable != expected or supplied != allowed or any(s["foreign"] for s in sites):
            raise SystemExit("incorrect type-only or recovered HOL4 bitwise operations")
    else:
        if unavailable or printers.keys() != specs.keys():
            raise SystemExit("incomplete Isabelle bitwise operations")
        bindings = {k: {"val": line, "representation": printers[k]} for k, line in specs.items()}
        check_bindings(BITWISE, result, bindings, target)


# Require all issued jobs of every successful test root. Only the
# partial Out10 history may still lack readings. A missing import
# cannot excuse a root decline. Allow these two gaps to close.
OUT10_DECLINES = {(3, 29, 1, "install"), (4, 38, 1, "install")}


def check_readings(row, t, counts):
    path, data = row["path"], row[t]
    for mode in ("standard", "mathematical", "supplied", "completed", "refutation"):
        if mode not in data:
            continue
        result = data[mode]
        partial = mode == "refutation" and path == OUT10
        linked = result["phase"] == "ok" or partial
        if ("typed" in result) != linked:
            raise SystemExit(f"unexpected or absent reading for {path} on {t} with {mode}")
        if not linked:
            continue
        typed = result["typed"]
        imports = typed["imports"]
        if ([f for f, _ in imports] != [f for f in result["order"] if f != path]
                or any(type(ok) is not bool for _, ok in imports)):
            raise SystemExit(f"incomplete import readings for {path} on {t} with {mode}")
        if (typed["truth"] is not None or "claims" in result
                or any(c["file"] == path for c in result["closedClaims"] + result["openClaims"])):
            raise SystemExit(f"unexpected claim or evaluation in {path} on {t}")
        n, matched, missing = result["rootJobs"], typed["rootMatched"], typed["exceptions"]
        indices = [site["index"] for site in missing]
        if (typed.get("rootRead") is not (not missing) or type(matched) is not int
                or matched + len(missing) != n or matched < 0 or indices != sorted(set(indices))
                or any(i < 0 or i >= n for i in indices)):
            raise SystemExit(f"incomplete root readings for {path} on {t} with {mode}")
        allowed = OUT10_DECLINES if partial else ()
        for site in missing:
            position = site["index"], site["line"], site["column"]
            if any(type(v) is not int for v in position) or (*position, site["kind"]) not in allowed:
                raise SystemExit(f"new reading decline in {path} on {t} with {mode} at {site}")
        policy = "partial" if partial else mode
        counts[policy + "-issued-root-jobs"] += n
        counts[policy + "-read-root-jobs"] += matched
        counts[policy + "-read-entire-root"] += not missing
        complete = not missing and all(ok for _, ok in imports)
        if typed.get("certificate") is not complete:
            raise SystemExit(f"Whole certificate disagrees with file readings for {path} on {t} with {mode}")
        if not partial and not complete:
            declined = [f for f, ok in imports if not ok]
            raise SystemExit(f"no Whole certificate for {path} on {t} with {mode}, declined imports {declined}")
        counts[policy + "-read-entire-closure"] += complete
        counts[policy + "-certified"] += typed["certificate"]


def check_success(row, t, mode, by_path):
    path = row["path"]
    result = row[t][mode]
    if (sorted(result["order"]) != sorted(row["closure"])
            or any(by_path[p]["ast"] is None for p in row["closure"])):
        raise SystemExit(f"incomplete named link in {path} on {t}")
    check_jobs(row, t, mode, by_path, observe=False)
    for dep in row["closure"][1:]:
        if dep in ("library/num.lem", "library/string.lem"):
            check_bindings(dep, result, by_path[dep][t]["scalarBindings"], mode)
    if BITWISE in row["closure"]:
        check_bitwise(result, t, by_path[BITWISE][t]["inventory"], recovered=mode == "recovered")
    if mode in ("supplied", "completed", "recovered") or (mode == "adapted" and row[t].get("supplies")):
        check_extra_sites(row, t, by_path, mode)
    if "library/list.lem" in row["closure"]:
        check_list_claims(result, f"{path} on {t} with {mode}")
    # Verify the span-based count independently via the qualified definition
    # keys and the reported claim and installation sites. A closure can have
    # hundreds of jobs even when its root has none.
    name = Path(path).stem
    owner = name[0].upper() + name[1:]
    direct = sum(key[0] == owner for key in result["definitions"])
    for field in ("closedClaims", "openClaims", "installations"):
        direct += sum(site["file"] == path for site in result[field])
    if direct != result["rootJobs"] or (direct and row[t]["selection"] != "active"):
        raise SystemExit(f"inconsistent root job count for {path} on {t}")


def check_refutation(row, target, by_path, enabled):
    """Count certified negative obligations separately from every form of success."""
    path, data = row["path"], row[target]
    expected = enabled and path in REFUTATIONS
    if ("refutation" in data) != expected:
        raise SystemExit(f"missing or unexpected refutation for {path} on {target}")
    if not expected:
        return None
    result = data["refutation"]
    if (result.get("phase") != "refuted" or result.get("kind") != REFUTATIONS[path]
            or any(data[m]["phase"] == "ok" for m in ("standard", "mathematical", "supplied") if m in data)):
        raise SystemExit(f"lost or counted an impossible request in {path} on {target}")
    if path != OUT10:
        line, types, ctors = ((3, ["C"], ["C1", "C2", "C3"]) if result["kind"] == "fullArrow"
                              else (61, ["x", "y"], ["N", "O"]))
        if result != dict(phase="refuted", kind=REFUTATIONS[path], line=line, types=types, constructors=ctors):
            raise SystemExit(f"changed certified type group in {path} on {target}")
        return "refuted-datatypes"

    check_success(row, target, "refutation", by_path)
    ref = data["upstream"]
    rules = ["ax_app", "ctx_app_fun", "ctx_app_arg"]
    witnesses = [name + "_witness" for name in rules]
    tags = ["T_var", "T_lam", "T_app"]
    exports = ["reduce", "reduce_check", *witnesses]
    sites = [s for s in result["installations"] if s["file"] == path]
    defs = [k[1:] for k in result["definitions"] if k[0] == "Out10"]
    if (ref["emitted"] or "No translation for relation reduce, mode input -> output" not in ref["message"]
            or "Blocking rule is ctx_app_arg" not in ref["message"]
            or len(row["closure"]) != 18 or result["rootJobs"] != 5 or not result["separated"]
            or result["key"] != ["Out10", "eval"] or not result["absent"] or result["rules"] != rules
            or defs != [["is_val_of_term"]] or [s["line"] for s in sites] != [4, 6, 29, 38]
            or any(s["scope"] != ["Out10"] or s["foreign"] or s["families"] for s in sites)
            or [s["typeBindings"] for s in sites] != [["var"], ["term"], [], []]
            or [s["types"] for s in sites] != [[], ["term"], [], ["reduce_witness"]]
            or [s["constructors"] for s in sites] != [[], tags, [], witnesses]
            or [s["values"] for s in sites] != [[], tags, ["tsubst_term"], exports]
            or [s["metadata"] for s in sites] != [[], [], [], ["eval"]]):
        raise SystemExit(f"incorrect Out10 partial development or eval request on {target}")
    return "refuted-with-witnesses"


def check_supplies(row, target, enabled):
    """Reserve the extra run for named dependencies with an explicit additional interpretation."""
    needed = []
    if enabled:
        if row["closure"] == ["manual/display43.lem"]:
            needed.append("Display43.map")
        if "library/list_extra.lem" in row["closure"]:
            needed.append("unfoldr")
        if "library/machine_word.lem" in row["closure"]:
            needed.append("widths")
        if target == "hol" and "library/set_extra.lem" in row["closure"]:
            needed.append("orderedARB")
        if row["path"] == "tests/ident_backend/basic_typedefs.lem":
            needed.extend(["Basic_typedefs.t22", "Basic_typedefs.t23", "Basic_typedefs.t24"])
        if row["path"] == "tests/backends/classes2.lem":
            needed.append("binaryFold")
        if row["path"] == "tests/backends/pats3.lem":
            needed.append("recursiveClauses")
    data = row[target]
    trial = COMPLETIONS.get(row["path"]) if enabled else None
    if data.get("completion") != (trial[0] if trial else None) or ("completed" in data) != bool(trial):
        raise SystemExit(f"wrong pattern completion for {row['path']} on {target}")
    if data.get("supplies", []) != needed or ("supplied" in data) != bool(needed):
        raise SystemExit(f"wrong additional interpretations for {row['path']} on {target}")
    return needed


def summarize(rows, baseline, *, supplements=False):
    totals, blocked = defaultdict(Counter), defaultdict(list)
    by_path = {r["path"]: r for r in rows}
    previous = {r["path"]: r for r in baseline["roots"]} if baseline else {}
    if baseline:
        positives = {p for p, x in previous.items()
                     if x["group"] in ("library", "examples", "manual", "context")
                     or (x["group"] == "tests" and any(x[t]["upstream"]["phase"] == "checked" for t in TARGETS))}
        if positives != by_path.keys():
            raise SystemExit(f"different checkpoint roots: {sorted(positives ^ by_path.keys())}")
    for path, row in by_path.items():
        old = previous[path] if baseline else None
        if old and (old["sha256"] != row["sha256"] or old["closure"] != row["closure"]):
            raise SystemExit(f"different source or dependency closure for {path}")
        for t in TARGETS:
            data = row[t]
            ref = data["upstream"]
            if old and (ref["phase"], ref.get("emitted")) != (
                    old[t]["upstream"]["phase"], old[t]["upstream"].get("emitted")):
                raise SystemExit(f"different compiler decision for {path} on {t}")
            if ref["phase"] == "checked":
                modules = [Path(p).stem for p in row["closure"]]
                if ref["modules"] != sorted(p[0].upper() + p[1:] for p in modules):
                    raise SystemExit(f"reference module closure differs for {path} on {t}")
            data["selection"] = classify(row, t)
            check_displays(row, t)
            counts = totals[row["group"] + "/" + t]
            counts["roots"] += 1
            counts["ast"] += row["ast"] is not None
            counts[data["selection"]] += 1
            counts["checked"] += ref["phase"] == "checked"
            counts["emitted"] += ref.get("emitted", False)
            check_library(row, t)
            check_manual_import(row, t)
            modes = dict(POLICIES)
            if check_supplies(row, t, supplements):
                modes["supplied"] = None
                counts["supplied-attempts"] += 1
                control = data["mathematical"]["phase"] == "ok"
                extra = data["supplied"]["phase"] == "ok"
                counts["supplied-gained-over-mathematical"] += extra and not control
                counts["supplied-lost-vs-mathematical"] += control and not extra
            if "completed" in data:
                modes["completed"] = None
                counts["completed-attempts"] += 1
                strict = data["supplied"]["phase"] == "ok"
                opt = data["completed"]["phase"] == "ok"
                counts["completed-gained-over-supplied"] += opt and not strict
                counts["completed-lost-vs-supplied"] += strict and not opt
                check_completion(row, t)
            if supplements:
                check_configured(row, t)
            refuted = check_refutation(row, t, by_path, supplements)
            if refuted:
                counts[refuted] += 1
            if row["group"] == "tests":
                check_readings(row, t, counts)
            if "adapted" in data:
                modes["adapted"] = None
                counts["adapted-attempts"] += 1
                example_adapters.check(row, t, by_path)
                if "recovered" in data:
                    modes["recovered"] = None
                    counts["recovered-attempts"] += 1
            for mode, before in modes.items():
                result = data[mode]
                ok = result["phase"] == "ok"
                if old and before:
                    prev = status(old[t][before])
                    data.setdefault("baseline", {})[before] = prev
                    counts[mode + "-gained"] += ok and prev["phase"] != "ok"
                    counts[mode + "-lost"] += not ok and prev["phase"] == "ok"
                if ok:
                    check_success(row, t, mode, by_path)
                    counts[mode + "-ok"] += 1
                    counts[mode + "-with-root-jobs"] += result["rootJobs"] > 0
                    counts[mode + "-reference-rejected"] += ref["phase"] != "checked"
                else:
                    counts[mode + "-dependency"] += result["file"] in row["closure"][1:]
                    key = (t, mode, result["phase"], result["file"], result["line"], result["message"])
                    blocked[key].append(path)
    blockers = []
    for (t, mode, phase, name, line, message), paths in sorted(blocked.items(), key=lambda x: (-len(x[1]), x[0])):
        blockers.append(dict(target=t, policy=mode, phase=phase, file=name, line=line, message=message,
                             groups=dict(Counter(by_path[p]["group"] for p in paths)), paths=paths))
    return dict(totals), blockers


def compiled_standard(work, *, test_adapters=False, example_readings=False):
    """Build one temporary shared library, excluding the interpreter-only test supplies."""
    names = set()
    modules = ["Standard.TheSpec.Thms", "Library.Lists.Unfoldr.Adapter", "Library.Collections.Ordered.Defs"]
    if test_adapters:
        modules.extend(["Standard.Opaque.BasicTypedefs", "Recursion.Clauses.Written.Read", "Recursion.Nominal.Binary.Written.Read",
                        "Pattern.Source.Completion.Whole", "Library.Whole.Supplied", "Recursion.Unfold.Written.Local.Read",
                        "Indreln.Source.Coverage.Inputs.Thms", "Numeric.Source.Whole.Clients",
                        "Datatype.Source.Refutations.Defs", "Recursion.Examples.Out10.Checked"])
    if example_readings:
        modules.extend(example_adapters.READING_MODULES)
    for suffix in modules:
        root = "Silmaril.Logic.Lem." + suffix
        names.add(root)
        names.update(json.loads(run("lake", "-q", "query", "--json", f"+{root}:transImports")))
    objects = run("lake", "-q", "--wfail", "query", "--json",
                  *(f"+{name}:o.export" for name in sorted(names))).splitlines()
    if len(objects) != len(names):
        raise SystemExit("incomplete Standard object build")
    # A response file also works with long checkout paths and spaces.
    rsp = work / "objects.rsp"
    rsp.write_text("\n".join(json.dumps(json.loads(p), ensure_ascii=False) for p in objects), encoding="utf-8")
    dll = work / "standard.so"
    run("lake", "env", "leanc", "-shared", "-o", dll, f"@{rsp}")
    return [f"--load-dynlib={dll}"]


def checkpoint(work, remote, jobs, baseline, *, libraries=False, examples=False, tests=False,
               supplements=False, native=False, adapters=False, recover=False, whole_examples=False):
    if whole_examples and (not examples or not supplements or adapters):
        raise SystemExit("--whole-examples requires --examples --supplements without --example-adapters")
    if recover and not adapters:
        raise SystemExit("--ppc-recovery requires --example-adapters")
    if adapters and not (examples and supplements):
        raise SystemExit("--example-adapters requires --examples --supplements")
    rev = run("git", "rev-parse", "HEAD", text=True).strip()
    dirty = bool(run("git", "status", "--porcelain"))
    if baseline and (baseline["schema"] != 3 or baseline["lem"] != REV or baseline["manual"] != MANUAL_SHA):
        raise SystemExit("incompatible coverage baseline")
    src = checkout(work, remote)
    run("make", "bin/lem", cwd=src)
    roots, refs, omitted = selection(src, work, jobs, libraries=libraries, examples=examples, tests=tests)
    groups = replay_groups(libraries, examples, tests)
    if supplements and "examples" in groups and BITWISE not in roots:
        raise SystemExit(f"missing positive client: {BITWISE}")
    if (libraries or examples or tests) and baseline:
        baseline = dict(baseline, roots=[r for r in baseline["roots"] if r["group"] in groups])
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Surface.Tests",
        "+Silmaril.Logic.Lem.Standard.TheSpec.Thms", "+Silmaril.Logic.Lem.Library.Tests")
    compiled = (compiled_standard(work, test_adapters="tests" in groups, example_readings=whole_examples)
                if native else compiled_libraries())
    env = driver_environment(work, coverage=True, ppc=adapters or whole_examples)
    if "tests" in groups:
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Shallow.Standard")
        run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
            HERE / "positive/Boundary.lean", env=env)
    output = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 *compiled, "--run", HERE / "Coverage.lean",
                 "--supplements" if supplements else "--checkpoint", src, *roots,
                 env=env)
    (owners, catalog), *rows = map(json.loads, output.splitlines())
    if sorted(owners) != sorted(Path(p).stem.capitalize() for p in roots if roots[p]["group"] == "library"):
        raise SystemExit("the protected module names differ from the pinned library")
    if [r["path"] for r in rows] != list(roots):
        raise SystemExit("incomplete named-source replay")
    for row in rows:
        row.update(roots[row["path"]])
    if adapters or whole_examples:
        example_adapters.replay(work, src, rows, refs, compiled, env, recover=recover, whole=whole_examples)
    ast = ast_hashes(src, roots, records={r["path"]: r for r in rows})
    for row in rows:
        path = row["path"]
        row.update(sha256=sha256((src / path).read_bytes()).hexdigest(), ast=ast[path])
        for t in TARGETS:
            row[t]["upstream"], printed = refs[path, t]
            if path in ("library/num.lem", "library/string.lem"):
                check_primitives(path, row[t], printed, catalog)
    if examples or any(r["group"] == "examples" for r in rows):
        check_examples(rows)
    if "tests" in groups:
        check_test_selection(rows, omitted)
    summary, blockers = summarize(rows, baseline, supplements=supplements)
    if rev != run("git", "rev-parse", "HEAD", text=True).strip():
        raise SystemExit("Silmaril changed during the replay")
    readings = {"exampleReadings": example_adapters.whole_summary(rows)} if whole_examples else {}
    return dict(**readings, silmaril=rev, dirty=dirty or bool(run("git", "status", "--porcelain")),
                lem=REV, manual=MANUAL_SHA, baseline=baseline["silmaril"] if baseline else None,
                librariesOnly=libraries, examplesOnly=examples, librariesAndTests=tests,
                supplements=supplements, nativeStandard=native, exampleAdapters=adapters, ppcRecovery=recover,
                summary=summary, blockers=blockers, omittedTests=omitted, roots=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--baseline", type=Path)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--examples", action="store_true", help="check all 12 examples and the 30 library roots")
    scope.add_argument("--libraries", action="store_true", help="restrict the checkpoint to all 30 library roots")
    scope.add_argument("--tests", action="store_true", help="check the 16 positive tests and the 30 library roots")
    parser.add_argument("--supplements", action="store_true",
                        help="also try the named supplies, checked recursion adapters and separate root-only "
                             "pattern completions alongside both regular profiles")
    parser.add_argument("--example-adapters", action="store_true",
                        help="add the Cmm, nominal and PPC policies to --examples --supplements")
    parser.add_argument("--whole-examples", action="store_true",
                        help="audit the intact --examples --supplements links and Whole jobs without running clients")
    parser.add_argument("--ppc-recovery", action="store_true",
                        help="also interpret six unavailable PPC operations on HOL4 under a separate policy")
    parser.add_argument("--native", action="store_true",
                        help="build and load the entire Standard checker as a shared library (Linux)")
    args = parser.parse_args()
    remote = str(args.repository.resolve()) if args.repository else URL
    base = json.loads(args.baseline.read_bytes()) if args.baseline else None
    with tempfile.TemporaryDirectory() as tmp:
        ledger = checkpoint(Path(tmp), remote, args.jobs, base,
                            libraries=args.libraries, examples=args.examples, tests=args.tests,
                            supplements=args.supplements, native=args.native, adapters=args.example_adapters,
                            recover=args.ppc_recovery, whole_examples=args.whole_examples)
    args.out.write_text(json.dumps(ledger, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    for group, counts in ledger["summary"].items():
        print(group, dict(counts))
