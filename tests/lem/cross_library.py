#!/usr/bin/env python3
"""Replay whole library roots with both selections of the mathematical Standard profile."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run
from coverage import compiled_libraries, driver_environment
from cross_target import kernel_bool

# Counts include dependencies. A schema is not a concrete assertion.
EXPECTED = {
    "assert_extra": (0, 0), "basic_classes": (31, 0), "bool": (22, 0),
    "debug": (0, 0), "either": (587, 44), "function": (31, 0), "function_extra": (433, 5),
    "list": (565, 44), "map": (676, 63), "map_extra": (678, 63),
    "maybe": (54, 4), "maybe_extra": (54, 4),
    "num": (398, 0), "num_extra": (595, 44), "set": (639, 59), "set_helpers": (421, 4),
    "show": (593, 44), "sorting": (580, 56), "string": (593, 44), "tuple": (38, 3),
    "word": (780, 45),
}

AGREEMENT = {"bool", "basic_classes", "function", "maybe", "maybe_extra", "tuple"}


def verify_agreement(row):
    name = Path(row["sources"][0]).stem
    if name not in AGREEMENT:
        return
    result = row.get("agreement")
    if not result or "error" in result:
        raise SystemExit(f"{name} lost comparison of its original claims and definitions: {result}")
    claims = result["claims"]
    if not claims or len(claims) != sum(EXPECTED[name]):
        raise SystemExit(f"missing compound claims in {name}")
    for key, passes in claims:
        if passes not in (0, 1, 2):
            raise SystemExit(f"{name} failed to align {key}")
    # Replay the named source installation, even if there is a later inline override.
    definitions = []
    if name != "bool":
        definitions = [[["Basic_classes", "pairGreater"], [339, 339]],
                       [["Basic_classes", "pairGreaterEq"], [340, 340]]]
    if name in {"maybe", "maybe_extra"}:
        definitions.append([["Maybe", "maybeEqual"], [44, 44]])
    if result["definitions"] != definitions:
        raise SystemExit(f"unexpected final-instance replays in {name}: {result['definitions']}")


# Root claims only, unlike AGREEMENT above. A null pass count means the
# chosen pairs and expansion budget did not confirm agreement.
LIBRARY_CLAIMS = {
    "num": (367, 293, {"nat_test5", "nat_test6", "int_test5", "integer_test6"}),
    "set": (89, 8, {"isSubsetOf_def", "isSubsetOf_eq", "union_in", "difference_in", "intersection_in", "isSubsetOf_refl"}),
    "map": (41, 25, {"lookup_empty", "lookup_insert", "member_empty", "member_insert", "singleton_size"}),
}


def verify_library_claims(row):
    name = Path(row["sources"][0]).stem
    if name not in LIBRARY_CLAIMS:
        return
    report = row.get("libraryAgreement")
    if not report or "error" in report:
        raise SystemExit(f"missing library comparison for {name}: {report}")
    numbers = {tuple(k) for k in report["numbers"]}
    if len(numbers) != 106 or ("Num", "realSqrt") in numbers:
        raise SystemExit(f"changed shared Num catalogue in {name}")
    collections = report["collections"]
    if collections != row["uniformCollections"] or ["Map", "union"] in collections:
        raise SystemExit(f"changed common collections in {name}")
    total, minimum, required = LIBRARY_CLAIMS[name]
    claims = report["claims"]
    seen, matched = set(), set()
    for (owner, label), passes in claims:
        if owner != name.capitalize() or label in seen or passes not in (None, 0, 1, 2, 3):
            raise SystemExit(f"invalid claim comparison {owner}.{label} in {name}")
        seen.add(label)
        if passes is not None:
            matched.add(label)
    if len(seen) != total or len(matched) < minimum or required - matched:
        raise SystemExit(f"{name} aligned {len(matched)}/{len(seen)} claims, missing {sorted(required - matched)}")
    print(f"{name}: aligned {len(matched)}/{total} named root claims with library operations.")


def closures(work, src):
    paths = run("git", "ls-files", "library/*.lem", cwd=src, text=True).splitlines()
    names = {Path(path).stem.capitalize(): path for path in paths}
    if len(names) != 30:
        raise SystemExit("unexpected Lem library")
    batches = []
    rejected = {}
    emitted = {}
    for path in paths:
        with tempfile.TemporaryDirectory(dir=work) as out:
            result = subprocess.run(
                [src / "bin/lem", "-hol", "-isa", "-print_env", "-wl", "ign",
                 "-auxiliary_level", "auto", "-outdir", out, path],
                cwd=src, env=dict(os.environ, LEMLIB="library"), capture_output=True, text=True, timeout=120,
            )
            if result.returncode == 0:
                name = Path(path).stem
                emitted[path] = {}
                for filename in (f"lem_{name}Script.sml", f"Lem_{name}.thy"):
                    content = (Path(out) / filename).read_bytes()
                    if not content:
                        raise SystemExit(f"empty reference output {filename}")
                    emitted[path][filename] = sha256(content).hexdigest()
        if result.returncode:
            if path != "library/transform.lem" or "unbound variable: find_non_pure" not in result.stderr:
                raise SystemExit(f"unexpected pinned failure for {path}\n{result.stderr}")
            # This file has one import. Its dependency has already emitted.
            parent, = [b for b in batches if b[0] == "library/pervasives_extra.lem"]
            batches.append([path, *sorted(parent)])
            rejected[path] = result.stderr.strip()
            continue
        modules = re.findall(r"^module (\w+) = struct$", result.stdout, re.M)
        files = {names[m] for m in modules}
        if path not in files or len(files) != len(modules):
            raise SystemExit(f"ambiguous reference closure for {path}")
        batches.append([path, *sorted(files - {path})])
    return batches, rejected, emitted


WORD_GAPS = [(1361, "wordFromNatural"), (1438, "signedLess"), (1439, "signedLessEq"),
             (1572, "zeroExtend"), (1633, "signedDivide"), (1648, "wordFromInteger"), (1653, "signExtend")]


def verify_widths(result):
    if "error" in result or not result["sameTypes"] or result["strict"]:
        raise SystemExit(f"changed joint Machine_word inspection with release widths: {result}")
    hol, isa = (list(map(tuple, result[k])) for k in ("hol", "isa"))
    extra = ("Machine_word", "size_test")
    if (len(hol) != 50 or len(set(hol)) != 50 or len(isa) != 51
            or extra in hol or set(isa) != set(hol) | {extra}):
        raise SystemExit("unexpected target selections for Machine_word claims")
    gaps = [{"file": "library/machine_word.lem", "line": line, "keys": [["Machine_word", name]]}
            for line, name in WORD_GAPS]
    if result["gaps"] != gaps:
        raise SystemExit(f"changed excluded Machine_word definitions: {result['gaps']}")
    print(f"Machine_word with release widths: both links succeeded with equal carriers. "
          f"Strict comparison declined {len(gaps)} excluded bodies.")


def verify_references(work, src, jobs, batches, rejected):
    """Use the checkpoint's central inputs. Compare both single selections to the combined compiler run."""
    from checkpoint import selection

    roots, refs, _ = selection(src, work, jobs, libraries=True)
    if set(roots) != {b[0] for b in batches} or list(rejected) != ["library/transform.lem"]:
        raise SystemExit("changed pinned reference roots")
    for batch in batches:
        root = batch[0]
        modules = sorted(Path(p).stem.capitalize() for p in batch)
        for target in ("hol", "isabelle"):
            ref, _ = refs[root, target]
            if root in rejected:
                if ref["phase"] != "type" or "find_non_pure" not in ref["message"]:
                    raise SystemExit(f"changed negative reference control for {target}")
            elif not ref.get("emitted") or ref.get("modules") != modules:
                raise SystemExit(f"{target} compiler disagrees with combined environment for {root}")


def verify_class_replays(roots, whole):
    """Compare actual definition notes by canonical key, separately on each side."""
    def index(rows):
        result = {}
        for row in rows:
            for entry in row["classReplays"]:
                key = tuple(entry["key"])
                if key in result or not entry["hol"] or not entry["isa"]:
                    raise SystemExit(f"duplicated or unpaired class definition {key}")
                result[key] = entry
        return result

    single, batch = index(roots), index([whole])
    if single.keys() != batch.keys() or len(batch) != 184:
        raise SystemExit("changed inventory of class definition notes")
    key = ("Set", "bigunionMap")
    base = [["Set", "bigunion"], ["Set", "map"]]
    default = base + [["Basic_classes", "#instance:11301"]]
    later = base + [["Set_extra", "#instance:6317"]]
    for t in ("hol", "isa"):
        if (single[key][t] != dict(stored=default, final=default, method="direct")
                or batch[key][t] != dict(stored=default, final=later, method="expanded")):
            raise SystemExit(f"lost the switch of SetType factories or its preservation check on {t}")
        for k in batch:
            a, b = single[k][t], batch[k][t]
            if k != key and a != b:
                raise SystemExit(f"whole-batch final-instance replay differs for {k} on {t}")
            if not b.get("method") and not b.get("error"):
                raise SystemExit(f"missing final-instance diagnostic for {k} on {t}")
    both = [k for k, r in batch.items() if all(r[t].get("method") for t in ("hol", "isa"))]
    if len(both) < 37 or ("Machine_word", "wordFromInteger") not in both:
        raise SystemExit("lost per-target final-instance certificates")
    print(f"Confirmed per-target preservation for {len(both)}/{len(batch)} distinct class definition keys.")


def verify_scheduled(roots, whole):
    """Check survival by job kind and per-target conformance at the final instance table."""
    ordinary = {"class", "mixed"}
    union_map = ("Set", "bigunionMap")
    split = {
        ("Machine_word", "wordFromNatural"): ("val", "mixed"),
        ("Map", "delete"): ("class", "val"),
        ("Relation", "relId"): ("mixed", "val"),
    }
    recursive = {
        ("List", "allDistinct"): "fold", ("List", "isPrefixOf"): "fold",
        ("Set", "leastFixedPoint"): "iteration", ("Set_extra", "leastFixedPointUnbounded"): "iteration",
    }

    def index(rows):
        result = {}
        for row in rows:
            legacy = {tuple(a["key"]): a for a in row["classReplays"]}
            for entry in row["scheduled"]:
                k = tuple(entry["key"])
                if k not in legacy or k in result or not entry.get("sameProfile") or not entry.get("sameFactories"):
                    raise SystemExit(f"lost paired qualification or preceding factory order: {entry}")
                result[k] = entry
                kinds = []
                for t in ("hol", "isa"):
                    a = entry[t]
                    kind = a.get("kind")
                    kinds.append(kind)
                    if "error" in a or a.get("line", 0) < 1 or list(k) in row[t]["unavailable"]:
                        raise SystemExit(f"missing live installation for {k} on {t}: {a}")
                    if kind in ordinary:
                        expected = "expanded" if row is whole and k == union_map else "direct"
                        if a.get("method") != expected or a["shape"] not in {"clear", "grouped"}:
                            raise SystemExit(f"unconfirmed original or final class body for {k} on {t}: {a}")
                        if k == union_map and any(a[f] != legacy[k][t][f] for f in ("stored", "final", "method")):
                            raise SystemExit(f"wrong supplier in scheduled {k} on {t}")
                    elif ("method" in a or legacy[k][t].get("method")
                          or not ((k in recursive and kind == recursive[k]) or (kind == "val" and a.get("saved")))):
                        raise SystemExit(f"unclassified nonordinary installation for {k} on {t}: {a}")
                if k in recursive and kinds != [recursive[k]] * 2:
                    raise SystemExit(f"lost recursive equations for {k}")
                if all(c in ordinary for c in kinds):
                    if not entry["sameGrouping"]:
                        raise SystemExit(f"changed plain tuple grouping: {entry}")
                elif kinds[0] != kinds[1] and tuple(kinds) != split.get(k):
                    raise SystemExit(f"unexpected selection of an implementation: {entry}")
            if len(row["scheduled"]) != len(legacy):
                raise SystemExit("incomplete scheduled job inventory")
        return result

    single, batch = index(roots), index([whole])
    if single.keys() != batch.keys() or not (split.keys() | recursive.keys()) <= batch.keys():
        raise SystemExit("different scheduled keys in roots and union")
    for k, pair in batch.items():
        if k in split and tuple(pair[t]["kind"] for t in ("hol", "isa")) != split[k]:
            raise SystemExit(f"lost supplied/ordinary distinction at {k}")
        if k != union_map and pair != single[k]:
            raise SystemExit(f"changed scheduled evidence across batches for {k}")
    for t, vals, direct in (("hol", 34, 40), ("isa", 35, 39)):
        counts = Counter(r[t]["kind"] for r in batch.values())
        grouped = sum(r[t].get("shape") == "grouped" for r in batch.values())
        if counts != {"val": vals, "class": direct, "mixed": 106, "fold": 2, "iteration": 2} or grouped != 22:
            raise SystemExit(f"changed scheduled implementations for {t}: {counts}, {grouped} grouped")
        print(f"{t} scheduled installations: {dict(counts)}.")
    both = sum(all(a[t]["kind"] in ordinary for t in ("hol", "isa")) for a in batch.values())
    if both != 144:
        raise SystemExit(f"expected 144 paired ordinary bodies, found {both}")
    print(f"Confirmed final-instance conformance within both selections for all {both} paired ordinary bodies.")

    # These are equations across targets for registered symbols. Do
    # not infer them from the intra-target preservation counts above.
    excluded = {("Map", "union"), ("Set_extra", "toOrderedListBy")}
    dual = {k for k, pair in batch.items() if all(pair[t]["kind"] == "val" for t in ("hol", "isa"))}
    sizes = {("Machine_word", op) for op in ("wordFromBitlist", "wordFromNumeral", "zeroExtend", "signExtend")}
    collections = dual - sizes - excluded
    if not (sizes | excluded) <= dual or len(collections) != 27:
        raise SystemExit("changed dual specification inventory")
    for row in [*roots, whole]:
        installed = {tuple(a["key"]) for a in row["scheduled"]}
        for group, expected in (("collections", collections), ("sizes", sizes), ("recursions", set(recursive))):
            found = row["agreement"].get(group) if row.get("agreement") else None
            wanted = sorted(expected & installed)
            if found is None or sorted(map(tuple, found)) != wanted:
                name = "whole" if row is whole else row["sources"][0]
                raise SystemExit(f"changed {group} agreement for {name}: expected {wanted}, got {found}")
    print(f"Cross-target agreement for {len(collections)} collection, {len(sizes)} Size and "
          f"{len(recursive)} recursive symbols. Two nonuniform and three mixed installations excluded.")


def claim_site(c):
    return tuple(c["key"]), c["file"], c["line"], c["kind"]


def verify_checkpoint(report, ledger):
    """Compare every single-target closure with the restriction of the joint union."""
    if (not ledger["supplements"] or ledger["dirty"] or report["dirty"]
            or ledger["silmaril"] != report["silmaril"] or ledger["lem"] != report["lem"]):
        raise SystemExit("expected supplemented replays at the same clean revisions")
    roots = [r for r in ledger["roots"] if r["group"] == "library"]
    independent = {r["path"]: r for r in roots}
    if len(roots) != len(independent) or independent.keys() != {r["sources"][0] for r in report["roots"]}:
        raise SystemExit("different library roots in checkpoint")
    for row in report["roots"]:
        path = row["sources"][0]
        source = independent[path]
        if source["sha256"] != row["rootSHA256"] or sorted(source["closure"]) != sorted(row["sources"]):
            raise SystemExit(f"checkpoint source or imports differ for {path}")
        for side, target in (("hol", "hol"), ("isa", "isabelle")):
            ref = source[target]
            result = ref.get("supplied", ref["mathematical"])
            if "referenceError" in row:
                if (result["phase"] != "link" or result["file"] != path or result["line"] != 213
                        or "find_non_pure" not in result["message"]):
                    raise SystemExit(f"checkpoint rejection differs for {path} on {target}")
                continue
            if (result["phase"] != "ok" or result["jobs"] != row[side]["jobs"]
                    or ref.get("supplies", []) != row[side]["supplies"]):
                raise SystemExit(f"checkpoint link differs for {path} on {target}")
            union = report["whole"][side]
            opened = set(map(tuple, union["openLabels"]))
            wanted = sorted((claim_site(c), tuple(c["key"]) in opened)
                            for c in union["claimSites"] if c["file"] in source["closure"])
            actual = sorted((claim_site(c), field == "openClaims")
                            for field in ("openClaims", "closedClaims") for c in result[field])
            if wanted != actual:
                raise SystemExit(f"checkpoint claim locations or open inputs differ for {path} on {target}")
    print("All checkpoint closures match the joint claim keys, locations, kinds and open/closed status.")


def verify_supplied(rows, whole):
    positive = [r for r in rows if "emittedSHA256" in r]
    if len(rows) != 30 or len(positive) != 29 or whole["sources"] != [r["sources"][0] for r in positive]:
        raise SystemExit("incomplete configured batches")
    negative, = (r for r in rows if "referenceError" in r)
    for t in ("hol", "isa"):
        e = negative[t].get("error", "")
        if "library/transform.lem:213:" not in e or "find_non_pure" not in e:
            raise SystemExit(f"changed rejection of Transform on {t}")
    for r in [*positive, whole]:
        name = "whole" if r is whole else r["sources"][0]
        if not all(r.get(k) for k in ("strict", "sameTypes", "sameBinders")):
            why = r.get("comparisonError") or r["hol"].get("error") or r["isa"].get("error")
            raise SystemExit(f"joint comparison failed for {name}: {why}")
        wanted = []
        if "library/basic_classes.lem" in r["sources"]:
            wanted += [["Basic_classes", "pairGreater"], ["Basic_classes", "pairGreaterEq"]]
        if "library/maybe.lem" in r["sources"]:
            wanted += [["Maybe", "maybeEqual"]]
        if r["finalChecks"] != [{"key": k, "checked": True} for k in wanted]:
            raise SystemExit(f"lost named final-instance check for {name}: {r['finalChecks']}")
        for t in ("hol", "isa"):
            if not r[t]["coversLabels"]:
                raise SystemExit(f"lost, duplicated or unexpected selected label in {name} on {t}")
            if [c["key"] for c in r[t]["claimSites"]] != r[t]["rootLabels"]:
                raise SystemExit(f"claim locations do not cover the labels in {name} on {t}")
    for t in ("hol", "isa"):
        for field in ("rootLabels", "openLabels", "unavailable"):
            independent = sorted(k for r in positive for k in r[t][field])
            if independent != sorted(whole[t][field]):
                raise SystemExit(f"whole-batch {field} differ from individual roots on {t}")
        sites = sorted(claim_site(c) for r in positive for c in r[t]["claimSites"])
        if sites != sorted(map(claim_site, whole[t]["claimSites"])):
            raise SystemExit(f"changed claim source locations on {t}")

    def order(a):
        return a["key"]

    excluded = sorted((a for r in positive for a in r["alternatives"]), key=order)
    if excluded != sorted(whole["alternatives"], key=order):
        raise SystemExit("changed excluded definitions across batches")
    inlines = sorted((tuple(k), line) for k, line in whole["excludedInlines"])
    if inlines != sorted((tuple(k), line) for r in positive for k, line in r["excludedInlines"]):
        raise SystemExit("changed excluded inline occurrences across batches")
    if (len(inlines) != 35 or len(set(inlines)) != 35 or len({k for k, _ in inlines}) != 32
            or (("Machine_word", "wordFromNumeral"), 1659) not in inlines):
        raise SystemExit("missing excluded inline alternatives")

    def rep_site(r):
        return tuple(r["scope"]), r["line"], r["target"]

    skipped = sorted(whole["skippedReps"], key=rep_site)
    if skipped != sorted((v for r in positive for v in r["skippedReps"]), key=rep_site):
        raise SystemExit("changed excluded representation sites across batches")
    if (len(set(map(rep_site, skipped))) != len(skipped)
            or Counter(v["status"] for v in skipped) != {"typed": 16, "foreign": 643, "undefined": 4}):
        raise SystemExit("changed coverage of excluded term representations")
    expected = {("Num", "natPow"): (384, "adjacent"), ("Num", "intPow"): (713, "adjacent")}
    expected.update({("Machine_word", k): (line, "private") for line, k in WORD_GAPS})
    if len(excluded) != len(expected) or {tuple(a["key"]): (a["line"], a.get("check")) for a in excluded} != expected:
        raise SystemExit("missing original OCaml definitions or unexpected typing route")
    for a in excluded:
        if a["check"] == "private":
            index = {"wordFromNatural": 0, "wordFromInteger": 0, "zeroExtend": 1, "signExtend": 1}.get(a["key"][1])
            needs = [] if index is None else [[["Machine_word", "Size"], index]]
            if a["needs"] != needs or not all(a["valLine"] <= l < a["line"] for l in a["anchors"]):
                raise SystemExit(f"changed prerequisite or original installation for {a['key']}")
    h, i = (set(map(tuple, whole[t]["rootLabels"])) for t in ("hol", "isa"))
    only_h = {("Set_extra", k) for k in ("in_univ_0", "in_univ_1", "in_univ_thm")}
    if len(h & i) != 1286 or h - i != only_h or i - h != {("Machine_word", "size_test")}:
        raise SystemExit("changed named claim selections")
    oh, oi = (set(map(tuple, whole[t]["openLabels"])) for t in ("hol", "isa"))
    if len(oh & oi) != 118 or oh - oi != {("Set_extra", "in_univ_thm")} or oi - oh:
        raise SystemExit("changed open claim selections")
    uh, ui = (set(map(tuple, whole[t]["unavailable"])) for t in ("hol", "isa"))
    missing = {("Num_extra", k) for k in ("integerDiv_t", "integerRem_f", "integerRem_t", "naturalOfString")}
    if len(uh) != 33 or ("Machine_word", "ocaml_inject") not in uh or uh - ui or ui - uh != missing:
        raise SystemExit("changed type-only exports")
    if whole["hol"]["factories"] != 542 or whole["isa"]["factories"] != 542:
        raise SystemExit("changed ordered factory count")
    verify_class_replays(positive, whole)
    verify_scheduled(positive, whole)
    print(f"Strict comparison passed on all {len(positive)} configured roots and their union. "
          f"Shared labels {len(h & i)}, HOL4 only {len(h - i)}, Isabelle only {len(i - h)}.")


def replay(work, src, compiled=False, jobs=1, release_widths=False, supplements=False):
    batches, rejected, emitted = closures(work, src)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Collections.Tests",
        "+Silmaril.Logic.Lem.CrossTarget.Compound.Tests", "+Silmaril.Logic.Lem.CrossTarget.Compound.Library.Tests")
    if supplements:
        verify_references(work, src, jobs, batches, rejected)
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.CrossTarget.Private.Tests",
            "+Silmaril.Logic.Lem.CrossTarget.Scheduled.Tests", "+Silmaril.Logic.Lem.CrossTarget.Scheduled.SetTests",
            "+Silmaril.Logic.Lem.CrossTarget.Scheduled.IterationTests", "+Silmaril.Logic.Lem.Library.Word.Configuration.Standard",
            "+Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Thms")
    env = driver_environment(work, coverage=supplements)
    driver = "CrossSupplied.lean" if supplements else "CrossLibrary.lean"
    lean = ["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true"]
    if release_widths:
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Word.Configuration.Thms")
        supply = Path("tests/lem/library/words/Logical.lean")
        output = work / supply.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        run(*lean, "-o", output, supply, env=env)
    if compiled and supplements:
        from checkpoint import compiled_standard
        lean.extend(compiled_standard(work))
    elif compiled:
        lean.extend(compiled_libraries())

    # Start the largest configured closures first, then restore source order.
    schedule = sorted(batches, key=len, reverse=True) if supplements else batches

    def group(i):
        part = schedule[i::jobs]
        manifest = work / f"batches-{i}.json"
        manifest.write_text(json.dumps(part), encoding="utf-8")
        try:
            rows = run(*lean, "--run", HERE / driver, src, manifest, text=True, env=env)
        except subprocess.CalledProcessError as exc:
            raise SystemExit(f"Lean replay failed in group {i}\n{exc.output}") from None
        results = [json.loads(row) for row in rows.splitlines()]
        if [r["sources"] for r in results] != part:
            raise SystemExit("missing or reordered roots")
        return results

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        if release_widths:
            machine = next(i for i, b in enumerate(batches) if b[0] == "library/machine_word.lem")
            widths = pool.submit(run, *lean, "--run", HERE / "CrossWidths.lean",
                                 src, *batches[machine], text=True, env=env)
        if supplements:
            manifest = work / "whole.json"
            manifest.write_text(json.dumps([[b[0] for b in batches if b[0] in emitted]]), encoding="utf-8")
            whole = pool.submit(run, *lean, "--run", HERE / driver, "--whole", src, manifest, env=env, text=True)
        groups = list(pool.map(group, range(min(jobs, len(batches)))))
    by_root = {row["sources"][0]: row for group_rows in groups for row in group_rows}
    results = [by_root[b[0]] for b in batches]
    if release_widths:
        results[machine]["releaseWidths"] = json.loads(widths.result())
    for r in results:
        root = r["sources"][0]
        r["rootSHA256"] = sha256((src / root).read_bytes()).hexdigest()
        if root in rejected:
            r["referenceError"] = rejected[root]
        else:
            r["emittedSHA256"] = emitted[root]
    if supplements:
        return results, json.loads(whole.result())
    return results


def verify(results):
    # This is a regression condition for the pinned roots. General source
    # batches can pass both individual links but fail the joint policy.
    for r in results:
        name = Path(r["sources"][0]).stem
        if "comparisonError" in r:
            raise SystemExit(f"{name} failed joint comparison: {r['comparisonError']}")
        if name in EXPECTED:
            for t in ["hol", "isa"]:
                if (r[t].get("closed"), r[t].get("open")) != EXPECTED[name]:
                    raise SystemExit(f"changed obligations in {name} on {t}: {r[t]}")
                if name == "num" and (r[t]["rootDecls"], r[t]["rootClosed"]) != (1428, 367):
                    raise SystemExit(f"missing original Num declarations or claims on {t}")
                if name == "function_extra" and (
                    r[t]["rootClosed"] != 12 or r[t]["rootOpen"] != [["Function_extra", "THE_spec"]]
                ):
                    raise SystemExit(f"missing Function_extra assertion or open THE_spec on {t}")
            if not r["manual"]:
                raise SystemExit(f"a tagged definition lost its preceding val in {name}")
            if name == "num":
                powers = [["Num", "natPow"], ["Num", "intPow"]]
                if r["rechecked"] != powers or r["powerImplementations"] != powers:
                    raise SystemExit("lost a power implementation or the signed recheck of its OCaml-only body")
            chain = "library/function.lem" in r["sources"]
            if not r["sameTypes"] or (chain and not r["functionChain"]):
                raise SystemExit(f"lost agreement for {name}")
        verify_agreement(r)
        verify_library_claims(r)
        if "releaseWidths" in r:
            verify_widths(r["releaseWidths"])
    checked = sum("sameTypes" in r for r in results)
    linked = [r for r in results if "error" not in r["hol"] and "error" not in r["isa"]]
    if checked != len(linked):
        raise SystemExit("incomplete comparison of individually accepted roots")
    emitted = sum("emittedSHA256" in r for r in results)
    print(f"Lem {REV}: both backends emitted {emitted}/{len(results)} roots. "
          f"Both Standard links succeeded on {len(linked)}. Joint comparison passed on {checked}.")
    aligned = {tuple(k) for r in results if r.get("agreement") for k, _ in r["agreement"]["claims"]}
    if len(aligned) != 68:
        raise SystemExit("changed count of aligned claim names")
    print(f"Compound comparison aligned {len(aligned)} distinct names across {len(AGREEMENT)} whole batches.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path, help="optional local Lem repository")
    parser.add_argument("--output", type=Path, required=True, help="per-root counts and first diagnostics")
    parser.add_argument("--kernel-bool", action="store_true", help="prove the entire Bool batch on this profile")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--supplements", action="store_true",
                      help="strictly compare all configured roots and their union, without running claims")
    mode.add_argument("--release-widths", action="store_true",
                        help="also inspect Machine_word with its declared widths, retaining coverage gaps")
    parser.add_argument("--compiled", action="store_true", help="load the file checker's compiled libraries for replay")
    parser.add_argument("--checkpoint", type=Path,
                        help="compare --supplements with a separate supplemented checkpoint JSON at this revision")
    parser.add_argument("--jobs", type=int, default=1, help="number of simultaneous Lean interpreters")
    args = parser.parse_args()
    if args.jobs <= 0:
        parser.error("--jobs must be positive")
    if args.checkpoint and (not args.supplements or args.checkpoint.resolve() == args.output.resolve()):
        parser.error("--checkpoint requires --supplements and a separate output")
    remote = str(args.repository.resolve()) if args.repository else URL
    revision = run("git", "rev-parse", "HEAD", text=True).strip()
    dirty = bool(run("git", "status", "--porcelain"))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, remote)
        run("make", "bin/lem", cwd=src)
        result = replay(work, src, args.compiled, args.jobs, args.release_widths, args.supplements)
        if run("git", "rev-parse", "HEAD", text=True).strip() != revision:
            raise SystemExit("Silmaril changed during replay")
        report = {"lem": REV, "silmaril": revision, "dirty": dirty or bool(run("git", "status", "--porcelain"))}
        if args.supplements:
            rows, whole = result
            report.update(roots=rows, whole=whole)
        else:
            rows = result
            report.update(roots=rows)
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if args.supplements:
            verify_supplied(rows, whole)
            if args.checkpoint:
                verify_checkpoint(report, json.loads(args.checkpoint.read_text(encoding="utf-8")))
        else:
            verify(rows)
        if args.kernel_bool:
            kernel_bool(work, src, mathematical=True)
