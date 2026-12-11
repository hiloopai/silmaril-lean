#!/usr/bin/env python3
"""Audit actual Lem file developments against the pinned target-specific compiler."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, URL, fetch, run, type_errors
from link import assertions
from library import basic
from library.consumer import replay

TARGETS = {"hol": "-hol", "isabelle": "-isa"}
REAL_SLICE = "real_slice/num.lem"
MANUAL = "doc/built-doc/lem-manual.html"
MANUAL_SHA = "8932a4e60d2b1bb09fbd2d8f0f40494972cad80ceb968b776e1e814ea565e567"


class Displays(HTMLParser):
    def __init__(self):
        super().__init__()
        self.blocks = {}
        self.inside = False

    def handle_starttag(self, tag, attrs):
        if tag == "pre":
            self.inside = True
            self.blocks[len(self.blocks) + 1] = [self.getpos()[0], ""]

    def handle_endtag(self, tag):
        if tag == "pre":
            self.inside = False

    def handle_data(self, data):
        if self.inside:
            self.blocks[len(self.blocks)][1] += data


def inputs(src, work):
    paths = run("git", "ls-files", "*.lem", cwd=src, text=True).splitlines()
    if len(paths) != 75:
        raise SystemExit("unexpected upstream corpus")
    roots = {name: {"group": name.split("/")[0]} for name in paths}
    manual = (src / MANUAL).read_bytes()
    p = Displays()
    p.feed(manual.decode())
    if sha256(manual).hexdigest() != MANUAL_SHA or len(p.blocks) != 54:
        raise SystemExit("manual block selection needs review")

    def add(group, blocks):
        name = group + "/display" + "_".join(map(str, blocks)) + ".lem"
        (src / group).mkdir(exist_ok=True)
        (src / name).write_bytes("\n".join(p.blocks[b][1] for b in blocks).encode())
        roots[name] = dict(group=group, blocks=blocks, html_lines=[p.blocks[b][0] for b in blocks])

    # Exclude commands, Isabelle output and grammar. Keep the three templates separate.
    for b in (7, 8, *range(11, 24), *range(41, 55)):
        add("templates" if b in (15, 16, 17) else "manual", [b])
    for related in ([8], [18], [19], [20, 21], [22], [23], [46, 47], [48, 49, 50]):
        add("context", [11] + related)  # block 11 is open import Pervasives

    (src / "negative").mkdir()
    for i, file in enumerate(type_errors(src, work), 1):
        name = f"negative/test{i:03d}.lem"
        file.rename(src / name)
        roots[name] = dict(group="negative", test=i)
    # Preserve the canonical module name and every line up to an
    # independently meaningful boundary. Never count these as full modules.
    original = "library/basic_classes.lem"
    lines = (src / original).read_bytes().splitlines(keepends=True)
    for last in (25, 60, 78):
        name = f"prefix/{last}/basic_classes.lem"
        (src / name).parent.mkdir(parents=True)
        (src / name).write_bytes(b"".join(lines[:last]))
        roots[name] = dict(group="prefix", original=original, lastLine=last)
    roots.update(basic.clients(src))
    # Thirteen primitive specifications and the two ordinary bodies in
    # Numbers.Fields.Examples, with the selected printer sites intact.
    ranges = ((150, 155), (198, 202), (1545, 1549), (1555, 1559), (1569, 1592), (1610, 1614),
              (1620, 1624), (1662, 1666), (1672, 1676), (1682, 1684), (1705, 1709), (1730, 1746))
    (src / REAL_SLICE).parent.mkdir()
    basic.write_slice(src, "library/num.lem", REAL_SLICE, ranges)
    roots[REAL_SLICE] = dict(group="real_slice", original="library/num.lem", ranges=ranges)
    # The first claim is refuted by a constantly false predicate. Neither
    # typechecking nor successful emission should turn it into evidence.
    path = "obligations/refutable.lem"
    text = "lemma test : forall f x. f x\nassert observation : false\n"
    (src / path).parent.mkdir()
    (src / path).write_text(text, encoding="utf-8")
    roots[path] = dict(group="obligations", source=text)
    return roots


def reference(src, name, target):
    # main.ml prints the environment after checking the closure, before backend
    # transformation. A failed emitter is a separate outcome from rejection.
    with tempfile.TemporaryDirectory() as out:
        r = subprocess.run([src / "bin/lem", TARGETS[target], "-print_env", "-wl", "ign",
                            "-outdir", out, name], cwd=src, env=dict(os.environ, LEMLIB="library"),
                           capture_output=True, text=True, timeout=120)
        message = r.stderr.strip().replace(str(src) + "/", "").replace(out, "<output>")
    if "No translation for relation" in message:
        message = message[message.index("No translation for relation"):]
    modules = re.findall(r"^module (\w+) = struct$", r.stdout, re.M)
    if modules:
        result = dict(phase="checked", modules=sorted(modules), emitted=r.returncode == 0)
        if r.returncode:
            result["message"] = message
    elif r.returncode == 1 and message:
        phase = "rejected"
        for fragment, label in (("Syntax error", "parse"), ("Unknown dependency", "dependency"),
                                ("Circular build", "dependency"), ("Type error", "type")):
            if fragment in message:
                phase = label
                break
        result = dict(phase=phase, message=message)
    else:
        raise SystemExit(f"unexpected compiler exit {r.returncode}: {name} {target} {message}")
    if name in (basic.ORIGINAL, basic.SLICE) and modules:
        result["signatures"] = basic.signatures(r.stdout)
    keep = name.startswith("examples/") or name in ("library/num.lem", "library/string.lem", REAL_SLICE)
    return result, r.stdout if keep else ""


def scalar_bindings(name, data, printed, catalog):
    mod = Path(name).stem.capitalize()
    values = {}
    for key, ty in catalog:
        if key[0] != mod:
            continue
        rows = [site for site in data["inventory"] if site["scope"] + site["name"] == key]
        specs = [r for r in rows if r["kind"] == "valWithoutBody"]
        reps = [r for r in rows if r["kind"] == "termRep"]
        actual = re.findall(rf"^  val {re.escape(key[1])} : (.+)$", printed, re.M)
        actual = [s.replace("(list char)", "list char") for s in actual]
        if len(specs) != 1 or len(reps) != 1 or actual != [ty]:
            raise SystemExit(f"missing or mismatched external {key}: {actual} vs {ty}")
        values[key[1]] = dict(signature=ty, val=specs[0]["line"], representation=reps[0]["line"])
    return values


def check_reals(data, original, target):
    """Use the exact real model only to check terms. No floating-point proxy."""
    result, default = data["logical"], data["standard"]
    bindings = data["realBindings"]
    if (not data["upstream"].get("emitted") or bindings != original["realBindings"] or len(bindings) != 13
            or result["phase"] != "ok" or not result["mathematicalReals"] or default.get("line") != 1545
            or "mathematical interpretation" not in default.get("message", "")):
        raise SystemExit(f"unexpected mathematical real profile on {target}")
    sites = result["installations"]
    observed = [(name, site["line"]) for site in sites for name in site["values"]]
    expected = [(name, binding["val"]) for name, binding in bindings.items()]
    printers = [s["line"] for s in data["inventory"] if s["kind"] in ("typeRep", "termRep")]
    if (sorted(observed) != sorted(expected) or [s["line"] for s in sites if s["foreign"]] != printers
            or result["definitions"] != [["Num", "realFromFrac"], ["Num", "integerSqrt"]]):
        raise SystemExit(f"missing Num.real value, printer or body on {target}")


def check_obligations(data, target):
    result = data["standard"]
    if (not data["upstream"].get("emitted") or result["phase"] != "ok"
            or result["claims"] != [[["Refutable", "observation"], False]]
            or len(result["openClaims"]) != 1):
        raise SystemExit(f"lost or misclassified a claim on {target}")
    logical = data["logical"]
    if (logical["phase"] != "ok" or "claims" in logical or logical["openClaims"] != result["openClaims"]
            or [c["key"] for c in logical["closedClaims"]] != [["Refutable", "observation"]]):
        raise SystemExit(f"lost or evaluated a logical obligation on {target}")
    claim, = result["openClaims"]
    param, = claim["params"]
    if (claim["key"] != ["Refutable", "test"] or claim["kind"] != "lemma"
            or claim["binders"] != [["f", f"'{param} -> bool"], ["x", f"'{param}"]]):
        raise SystemExit(f"incorrect open obligation on {target}")


def replay_bool(src, work, row):
    d = work / "ocaml"
    d.mkdir()
    run(src / "bin/lem", "-ocaml", "-wl", "ign", "-auxiliary_level", "all", "-outdir", d,
        "library/bool.lem", cwd=src, env=dict(os.environ, LEMLIB="library"))
    for target in TARGETS:
        checked = row[target]["import"]
        standard = row[target]["standard"]
        expected = standard.get("claims", [])
        if (standard["phase"] != "ok" or expected != checked.get("claims")
                or expected != row[target]["library"].get("claims")):
            raise SystemExit(f"incomplete standard Bool link for {target}")
        sites = standard["installations"]
        keys = [x for s in sites for x in s["values"]]
        representations = [s for s in sites if s["subjects"]]
        lines = [s["line"] for s in sites if s["subjects"] or "module rename" in s["metadata"]]
        if (keys != ["not", "&&", "||", "-->", "<->", "xor"] or lines != checked["obligations"]
                or [s["subjects"] for s in representations] != [[["Bool", k]] for k in keys[:-1]]
                or any(s["foreign"] for s in sites)):
            raise SystemExit(f"incorrect Bool installation sites for {target}")
        if len(expected) != 22 or not all(x[1] for x in expected) or len(checked["obligations"]) != 6:
            raise SystemExit(f"incomplete Bool import for {target}")
        if checked["client"] != [True, False]:
            raise SystemExit(f"Bool re-export client failed for {target}")
        # The OCaml file name reflects the source's module rename.
        assertions(d, [[["Lem_bool", label], value] for (_, label), value in expected])


def check_jobs(row, target, mode, by_path, *, observe=True):
    """Count every job and recover the selected claims, including their kinds when recorded."""
    result = row[target][mode]
    label = f"{row['path']} on {target} with {mode}"
    if mode in ("standard", "logical", "mathematical", "supplied", "completed") and not result["separated"]:
        raise SystemExit(f"runtime value at an unavailable key in {label}")
    expected = [(name, s["kind"], s["scope"] + s["name"]) for name in row["closure"]
                for s in by_path[name][target]["inventory"] if s["kind"] in ("assert", "lemma", "theorem")]
    if mode in ("logical", "mathematical") or not observe:
        if "claims" in result:
            raise SystemExit(f"evaluated claims in {label}")
        claims = [(c["file"], c["kind"], c["key"]) for c in result["closedClaims"] + result["openClaims"]]
    else:
        claims = [key for key, _ in result["claims"]] + [c["key"] for c in result["openClaims"]]
        expected = [key for _, _, key in expected]
    if len(claims) + len(result["definitions"]) + len(result["installations"]) != result["jobs"]:
        raise SystemExit(f"unreported job for {label}")
    if sorted(claims) != sorted(expected):
        raise SystemExit(f"linked claims differ from source declarations for {label}")


# Exact root lemmas in the unmodified structural modules. Inherited
# obligations are checked separately against the full source closure.
OPEN_LEMMAS = {
    "library/function.lem": [],
    "library/tuple.lem": ["fst_snd", "curry_uncurry", "uncurry_curry"],
    "library/maybe.lem": ["isJustNothing", "fromMaybe", "maybe_map", "maybe_bind"],
    "library/maybe_extra.lem": [],
}


def check_structural(path, result, target):
    """Distinguish a checked source override from a foreign selector printer."""
    if result["phase"] != "ok":
        raise SystemExit(f"failed logical {path} link for {target}: {result}")
    mod = Path(path).stem.capitalize()
    expected = [([mod, k], "lemma") for k in OPEN_LEMMAS[path]]
    opened = [(c["key"], c["kind"]) for c in result["openClaims"] if c["file"] == path]
    if opened != expected:
        raise SystemExit(f"unexpected open obligations in {path} on {target}: {opened}")
    sites = [s for s in result["installations"] if s["file"] == path]
    if mod == "Maybe":
        if not any(s["line"] == 144 and s["subjects"] == [[mod, "fromMaybe"]] and not s["foreign"] for s in sites):
            raise SystemExit(f"missing checked fromMaybe inline on {target}")
    if mod == "Maybe_extra":
        foreign = [s["line"] for s in sites if s["foreign"]]
        if [mod, "fromJust"] not in result["definitions"] or foreign != [19 if target == "hol" else 20]:
            raise SystemExit(f"missing fromJust definition or foreign site on {target}")


def summarize(rows):
    totals = {}
    by_path = {row["path"]: row for row in rows}
    for target in TARGETS:
        for row in rows:
            data = row[target]
            if row["path"] in OPEN_LEMMAS:
                check_structural(row["path"], data["logical"], target)
            counts = totals.setdefault((row["group"], target), Counter())
            counts["roots"] += 1
            counts["upstream-" + data["upstream"]["phase"]] += 1
            counts["backend-failure"] += data["upstream"].get("emitted") is False
            for mode in ("plain", "library", "standard", "logical"):
                result = data[mode]
                counts[mode + "-" + result["phase"]] += 1
                if result["phase"] == "ok":
                    check_jobs(row, target, mode, by_path)
                    if any(not b for _, b in result.get("claims", [])):
                        counts[mode + "-with-false-claims"] += 1
                    if any(s["foreign"] for s in result["installations"]):
                        counts[mode + "-with-foreign-sites"] += 1
                    if result["openClaims"]:
                        counts[mode + "-with-open-claims"] += 1
                if result.get("file") in row["closure"][1:]:
                    counts[mode + "-blocked-in-dependency"] += 1
                if result.get("rootJobs") == 0:
                    counts[mode + "-no-root-jobs"] += 1
                if result.get("jobs") == 0:
                    counts[mode + "-no-jobs"] += 1
                if result["phase"] == "ok" and data["upstream"].get("emitted") is False:
                    counts[mode + "-reference-emission-failed"] += 1
                if result["phase"] == "ok" and data["upstream"]["phase"] != "checked":
                    counts[mode + "-reference-rejected"] += 1
    return {group + "/" + t: dict(c) for (group, t), c in sorted(totals.items())}


def compiled_libraries():
    """Load the carrier planner and file checker in Lake's dependency order."""
    modules = {}
    # Boolean.Defs also pulls in Elaboration.Defs and Unavailable.Defs.
    for name in ("Datatype.Source.Check", "Library.Boolean.Defs"):
        root = "Silmaril.Logic.Lem." + name
        imports = json.loads(run("lake", "-q", "query", "--json", f"+{root}:transImports"))
        modules.update(dict.fromkeys([*imports, root]))
    targets = [f"+{name}:dynlib" for name in modules]
    paths = run("lake", "-q", "--wfail", "query", "--json", *targets).splitlines()
    if len(paths) != len(targets):
        raise SystemExit("incomplete checker build")
    return ["--load-dynlib=" + json.loads(path) for path in paths]


def driver_environment(work, *, coverage=False, ppc=False):
    """Build the shared, proof-carrying interpreter supplies outside the checkout."""
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Collections.Catalog.Thms")
    search = os.pathsep.join(filter(None, [str(work), os.getenv("LEAN_PATH")]))
    env = dict(os.environ, LEAN_PATH=search)
    modules = ["library/numbers/Logical", "standard/Logical"]
    if coverage or ppc:
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Word.Configuration.Thms",
            "+Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter",
            "+Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap.Defs",
            "+Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs",
            "+Silmaril.Logic.Lem.Datatype.Source.Refutations.Defs",
            "+Silmaril.Logic.Lem.Recursion.Examples.Out10.Checked",
            "+Silmaril.Logic.Lem.Recursion.Clauses.Adapter",
            "+Silmaril.Logic.Lem.Recursion.Nominal.Binary.Adapter",
            "+Silmaril.Logic.Lem.Pattern.Partial.Standard",
            "+Silmaril.Logic.Lem.Sugar.Standard.Defs",
            "+Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered")
        modules.extend(["library/words/Logical", "standard/Supplements", "standard/Report"])
    if coverage:
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Pattern.Source.Completion.Listed",
            "+Silmaril.Logic.Lem.Numeric.Source.Whole.Clients", "+Silmaril.Logic.Lem.Library.Whole.Supplied",
            "+Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Read",
            "+Silmaril.Logic.Lem.Recursion.Clauses.Written.Read",
            "+Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Read",
            "+Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Read",
            "+Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Thms")
        modules.extend(["positive/Relations", "positive/Reading", "positive/Imports"])
    if ppc:
        run("lake", "build", "--wfail",
            "+Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms", "+Silmaril.Logic.Lem.CrossTarget.Order.Export")
        modules.append("examples/PPC")
    for name in modules:
        module = Path("tests/lem") / (name + ".lean")
        output = work / module.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o", output, module, env=env)
    return env


def audit(src, work, jobs, compiled=False, logical_prefix=False):
    revision = run("git", "rev-parse", "HEAD", text=True).strip()
    dirty = bool(run("git", "status", "--porcelain"))
    roots = inputs(src, work)
    libraries = compiled_libraries() if compiled else []
    output = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", *libraries,
                 "--run", HERE / "Coverage.lean", src, *roots, env=driver_environment(work, coverage=True))
    catalog, *rows = map(json.loads, output.splitlines())
    if [r["path"] for r in rows] != list(roots) or len(catalog) != 37:
        raise SystemExit("incomplete Lean audit")
    by_path = {row["path"]: row for row in rows}
    tasks = [(row, target) for row in rows for target in TARGETS]
    with ThreadPoolExecutor(jobs) as pool:
        refs = pool.map(lambda pair: reference(src, pair[0]["path"], pair[1]), tasks)
        for (row, target), (ref, printed) in zip(tasks, refs, strict=True):
            name = row["path"]
            data = row[target]
            data["upstream"] = ref
            if ref["phase"] == "checked":
                mods = [Path(p).stem for p in row["closure"]]
                if ref["modules"] != sorted(m[0].upper() + m[1:] for m in mods):
                    raise SystemExit(f"reference module closure differs for {name} {target}")
            if name in ("library/num.lem", "library/string.lem"):
                data["scalarBindings"] = scalar_bindings(name, data, printed, catalog)
            if name in ("library/num.lem", REAL_SLICE):
                reals = by_path[REAL_SLICE][target]["import"]
                data["realBindings"] = scalar_bindings(name, data, printed, reals)
    for row in rows:
        name = row["path"]
        row.update(roots[name])
        source = (src / name).read_bytes()
        row["sha256"] = sha256(source).hexdigest()
        if name == "library/bool.lem":
            replay_bool(src, work, row)
        for t in TARGETS:
            if name == REAL_SLICE:
                check_reals(row[t], by_path["library/num.lem"][t], t)
            if row["group"] == "obligations":
                check_obligations(row[t], t)
            if name == basic.ORIGINAL:
                basic.check_sites(row[t]["logical"], t, name, row[t]["upstream"]["signatures"])
            if row["group"] in ("availability", "basic_slice"):
                basic.verify(row, t)
            if row.get("lastLine") == 25:
                eq_sites = [s for s in row[t]["standard"].get("installations", []) if s["file"] == name]
                aliases = [["isEqual", ["Basic_classes", "="]], ["isInequal", ["Basic_classes", "<>"]]]
                if not any(s["line"] == 22 and s["values"] == ["=", "<>"] and s["aliases"] == aliases
                           for s in eq_sites):
                    raise SystemExit(f"incomplete Eq class prefix for {t}")
                if [s["line"] for s in eq_sites if s["foreign"]] != ([10] if t == "hol" else []):
                    raise SystemExit(f"missing or misselected Eq import for {t}")
            if name == "library/assert_extra.lem" and row[t]["standard"].get("jobs") != 6:
                raise SystemExit(f"incomplete standard Assert_extra link for {t}")
            if name == "library/debug.lem" and row[t]["standard"].get("jobs") != 3:
                raise SystemExit(f"incomplete standard Debug link for {t}")
            if row.get("blocks") in ([42], [44]) and "equation" not in row[t]["import"]:
                raise SystemExit(f"manual Boolean equation failed for {name} {t}")
            for site in row[t].get("inventory", []):
                if site["kind"] in ("termRep", "typeRep"):
                    text = source[site["start"]:site["end"]].decode()
                    site["quoted"] = re.findall(r"`([^`]*)`", text)
        if row["group"] == "basic_slice" and row["case"] == "facade":
            basic.replay_facade(src, work, row, TARGETS)
    summary = summarize(rows)
    clients = replay(src, work, rows, TARGETS, catalog)
    if logical_prefix:
        prefix, = [row for row in rows if row.get("lastLine") == 78]
        basic.logical_prefix(src, work, prefix, TARGETS)
    if revision != run("git", "rev-parse", "HEAD", text=True).strip():
        raise SystemExit("Silmaril revision changed during the audit")
    return dict(schema=3, lem=REV, manual=MANUAL_SHA, silmaril=revision,
                dirty=dirty or bool(run("git", "status", "--porcelain")),
                summary=summary, roots=rows, clients=clients)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--compiled", action="store_true", help="Load Lake-compiled datatype and file checkers")
    parser.add_argument("--logical-prefix", action="store_true",
                        help="Also prove the Basic_classes equality import in the full predicate model")
    args = parser.parse_args()
    remote = str(args.repository.resolve()) if args.repository else URL
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = fetch(work, remote)
        run("make", "bin/lem", cwd=src)
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Standard.TheSpec.Thms", "+Silmaril.Logic.Lem.Library.Tests",
            "+Silmaril.Logic.Lem.Library.Adapter.Tests", "+Silmaril.Logic.Lem.Library.Standard.Tests")
        report = audit(src, work, args.jobs, args.compiled, args.logical_prefix)
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    for group, counts in report["summary"].items():
        print(group, counts)
