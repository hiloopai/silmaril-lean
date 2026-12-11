"""Additional whole-example policies and export checks for checkpoint.py."""

import json
import os
import re
import sys
from pathlib import Path

from check import HERE, run
from coverage import TARGETS

CMM = "examples/cpp/cmm.lem"
LIGHT = "examples/ocaml_light/caml_typedef.lem"
PPC = "examples/ppcmem-model/"
VALUE = PPC + "machineDefValue.lem"
TYPES = PPC + "machineDefTypes.lem"
THREAD = PPC + "machineDefThreadSubsystem.lem"
SYSTEM = PPC + "machineDefSystem.lem"
INSTRUCTION = PPC + "machineDefInstructionSemantics.lem"
STORAGE = PPC + "machineDefStorageSubsystem.lem"
SCHEMES = {INSTRUCTION: 74, STORAGE: 45, THREAD: 54, SYSTEM: 6}
UTILS = PPC + "machineDefUtils.lem"
READING_MODULES = ["Library.Whole.Supplied", "Library.Word.Installation.Bitwise",
                   "Directives.Cmm.Whole.Read", "Classes.Reconstruction.Whole.Scoped",
                   "Sugar.Source.Meaning.Signed.Thms", "Pattern.Source.Completion.Listed",
                   "Elaboration.Unavailable.Signatures.Whole",
                   "Recursion.Nominal.Mutual.Whole.Inputs.Read",
                   "Recursion.Nominal.Single.Read", "Recursion.Unfold.Written.Local.Nominal",
                   "Indreln.Source.Separate.Standard", "Indreln.Source.Separate.Whole.Thms",
                   "Standard.Cmm.Parameters.Defs",
                   "Recursion.Spine.Search.Written.Read", "Recursion.Spine.Clauses.Written.Read"]
RECOVERED = ["land", "lor", "lxor", "lnot", "lsl", "asr"]
HOL_REJECTION = (f'File "{VALUE}", line 117, character 56 to line 117, character 61\n'
                 "  Type error: unbound variable for targets {hol}: lxor")


def owner(path):
    stem = Path(path).stem
    return stem[0].upper() + stem[1:]


def section(env, module):
    text, = re.findall(rf"^module {module} = struct\n(.*?)^end$", env, re.M | re.S)
    return text


def signatures(path, text):
    """Only these four value-only printed sections are read back as specifications."""
    vals = re.findall(r"^  val (\w+) : (.*?)(?=^  val |\Z)", text, re.M | re.S)
    count = SCHEMES[path]
    if len(vals) != count or len(dict(vals)) != count:
        raise ValueError(f"unexpected printed exports of {path}")
    modules = "Pervasives_extra MachineDefTypes MachineDefValue"
    if path in (INSTRUCTION, THREAD):
        modules += " MachineDefFreshIds"
    if path == THREAD:
        modules += " Basic_classes"
    # The printer parenthesizes class constraints, unlike the source grammar.
    # The single constraint in these four sections retains its canonical path.
    specs = [f"val {n} : {' '.join(ty.split())}\n" for n, ty in vals]
    return f"open import {modules}\n" + "".join(specs).replace("(Basic_classes.Eq 'a) =>", "Basic_classes.Eq 'a =>")


def witness_policies(work, src, row, refs, compiled, env, *, hints_only=False):
    """Check the original OCaml Light installations and the grouped control."""
    # The standalone chain driver also imports checkpoint. Load it only
    # during the example replay, after that module has been initialized.
    sys.path.insert(0, str(HERE / "indreln"))
    from chain import checker_client, complete_tables, inventory, separate

    files = row["closure"]
    if files[0] != LIGHT or len(files) != 18:
        raise SystemExit("expected OCaml Light and all 17 imports")
    lean = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", *compiled, "--run"]
    source = src / LIGHT
    report = run(*lean, HERE / "indreln/Requests.lean", source, text=True, env=env)
    lines = source.read_bytes().splitlines(keepends=True)
    lem = src / "bin/lem"
    lib = dict(os.environ, LEMLIB=str(src / "library"))
    tables = {}
    for t, flag in TARGETS.items():
        ref, printed = refs[LIGHT, t]
        if not ref.get("emitted") or sorted(ref["modules"]) != sorted(map(owner, files)):
            raise SystemExit(f"different OCaml Light imports on {t}")
        tables[t] = complete_tables(work, lines, lem, flag, lib, report, printed)
        if not hints_only:
            checker_client(work, source, lem, flag, t, lib)
    if tables["hol"] != tables["isabelle"]:
        raise SystemExit("different OCaml Light binder proposals or generated schemes")
    symbols, hints = work / "symbols.lem", work / "hints.lem"
    for path, text in zip((symbols, hints), tables["hol"], strict=True):
        path.write_text(text, encoding="utf-8")
    if hints_only:
        return hints
    driver = [*lean, HERE / "indreln/Chain.lean"]
    inputs = [symbols, hints, *(src / f for f in files)]
    sites = separate(driver, inputs, report, env)
    # The interval control alone applies Chain.check to the originals.
    output = run(*driver, "--full", *inputs, text=True, env=env)
    for (t, flag), result in zip(TARGETS.items(), output.splitlines(), strict=True):
        heads, rules = inventory(report, refs[LIGHT, t][1])
        schemes = len(tables[t][0].splitlines())
        if result != f"{flag} {len(rules)} {schemes}":
            raise SystemExit(f"missing OCaml Light interval or client checks on {t}")
        checks = [c for _, c in heads.values() if c != "-"]
        children, = [deps for name, _, _, *deps in rules if name == "JdomE_cons"]
        row[t]["witnessSeparate"] = {
            "installationLines": sites, "clauses": len(rules), "predicates": list(heads),
            "schemes": schemes, "checkerGroupings": checks, "JdomE_cons": children,
            "modelClients": ["idxsub_client", "domain_client"], "producerDomainClient": "rejected",
        }
        row[t]["witnessInterval"] = {
            "batchedGroups": 31, "clauses": len(rules), "predicates": list(heads),
            "schemes": schemes, "checkerGroupings": checks, "JdomE_cons": children,
            "modelClient": "checked", "producerWitnessInput": "emitted",
            "producerConstructorClient": "rejected",
        }
    return hints


def replay(work, src, rows, refs, compiled, env, *, recover=False, whole=False):
    examples = {r["path"]: r for r in rows if r["group"] == "examples"}
    manifest = work / "examples.json"
    requests = []
    for path, row in examples.items():
        specs = []
        if whole:
            requests.append((row["closure"], specs))
            continue
        for t in TARGETS:
            result, printed = refs[path, t]
            if result["phase"] == "checked":
                text = section(printed, owner(path))
                result["printedValues"] = re.findall(r"^  val (\S+) :", text, re.M)
                if t == "isabelle":
                    for dep in row["closure"]:
                        if dep in SCHEMES:
                            interface = section(printed, owner(dep))
                            if interface != section(refs[dep, t][1], owner(dep)):
                                raise SystemExit(f"different imported interface of {dep} in {path}")
                            specs.append((dep, signatures(dep, interface)))
        requests.append((row["closure"], specs))
    manifest.write_text(json.dumps(requests), encoding="utf-8")
    modules = ["Directives.Cmm.Whole.Thms", "Library.Word.Compatibility.Recovery.Thms",
               "Standard.Cmm.Parameters.Defs", "Recursion.Spine.Search.Adapter",
               "Indreln.Source.Chain.Nominal", "Indreln.Source.Mapped.Whole.Inputs.Thms",
               "Indreln.Source.Separate.Standard", "Recursion.Spine.Environment.Input"]
    run("lake", "build", "--wfail", *("+Silmaril.Logic.Lem." + name for name in modules + READING_MODULES))
    hints = [witness_policies(work, src, examples[LIGHT], refs, compiled, env, hints_only=whole)] if LIGHT in examples else []
    for name in ("Recovery", "Readings"):
        run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
            "-o", work / f"tests/lem/examples/{name}.olean", HERE / f"examples/{name}.lean", env=env)
    output = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 *compiled, "--run", HERE / "examples/Whole.lean", src, manifest,
                 "whole" if whole else "recover" if recover else "selected", *hints, env=env)
    expected = []
    for path, row in examples.items():
        expected.extend((path, t) for t in TARGETS)
        if recover and VALUE in row["closure"]:
            expected.append((path, "recovered"))
    for (path, t), (root, (target, data)) in zip(expected, map(json.loads, output.splitlines()), strict=True):
        if (root, target) != (path, t):
            raise SystemExit(f"different example replay at {path} on {t}")
        if t == "recovered":
            examples[path]["hol"]["recovered"] = data
        else:
            examples[path][t]["whole" if whole else "adapted"] = data


def names(ast, indices):
    """Read written clause and predicate names from the independently compared AST."""
    for i in indices:
        d = ast[i]
        if "value" in d:
            defn, = d["value"]["defn"].values()
            clauses = defn["clauses"] if "clauses" in defn else [defn["binding"]]
            for clause in clauses:
                head = clause["head"]
                if "function" in head:
                    x = head["function"]["name"]
                else:
                    pat = head["value"]["pat"]["app"]
                    x, = pat["head"]
                    if pat["args"]:
                        raise SystemExit(f"unexpected export pattern at declaration {i}")
                yield i, "value", x
        if "relations" in d:
            for rel in d["relations"]["names"]:
                yield i, "relation", rel["name"]


def check_schemes(path, result, printed):
    """Check the pin's actual order and the two nontrivial Thread interfaces."""
    rows = result["checkedSchemes"][path]
    public = [x["name"] for x in result["exports"]]
    if path == THREAD:
        if public[-1] != "thread_trans":
            raise SystemExit("expected the final Thread predicate")
        public = public[-1:] + public[:-1]
    if len(rows) != SCHEMES[path] or [x["name"] for x in rows] != printed or public != printed:
        raise SystemExit(f"changed ordered interface in {path}")
    for x in rows:
        params = list(range(len(x["params"])))
        needs = []
        if path == THREAD and x["name"] == "accept_sync_barrier_ack_action":
            params = [1, 0]
        if path == THREAD and x["name"] == "fetch_cand":
            params, needs = [0], [[["Basic_classes", "Eq"], 0]]
        if x["params"] != params or x["needs"] != needs or x["slots"] != list(range(len(needs))):
            raise SystemExit(f"unexpected argument order or class in {path}: {x}")


def rejection(r, path, line, column, message):
    observed = tuple(r.get(k) for k in ("phase", "file", "line", "column", "message"))
    if observed != ("link", path, line, column, message):
        raise SystemExit(f"changed first rejection at {path}:{line}:{column}: {observed}")


def check_light(data):
    rejection(data["mathematical"], LIGHT, 324, 3, "expected an exhaustive outer list match")
    r = data["adapted"]
    for attempt in (r, r["mappedWithoutBatch"]):
        rejection(attempt, LIGHT, 1548, 2, "external relation in a generated block")
    interval = data["witnessInterval"]
    separate = data["witnessSeparate"]
    lines = separate["installationLines"]
    if (len(lines) != 46 or lines != sorted(set(lines)) or lines[:2] != [1476, 1536] or lines[-1] != 3893
            or separate["clauses"] != 310 or separate["schemes"] != 264 or len(separate["checkerGroupings"]) != 38
            or separate["modelClients"] != ["idxsub_client", "domain_client"]
            or separate["producerDomainClient"] != "rejected"
            or any(separate[k] != interval[k] for k in ("clauses", "schemes", "predicates", "checkerGroupings", "JdomE_cons"))):
        raise SystemExit("different OCaml Light separate installation or client checks")
    predicates = [name for _, kind, name in data["selectedNames"] if kind == "relation"]
    if (len(data["selectedSites"]["relations"]) != 46 or predicates != interval["predicates"]
            or interval["JdomE_cons"] != ["JdomE", "JdomEB"]):
        raise SystemExit("different OCaml Light relation sites or witness dependencies")


def check_cmm(data, t):
    if t == "hol":
        rejection(data["mathematical"], CMM, 1, 1, 'no active definition for ["Cmm", "minimal_elements"]')
    else:
        rejection(data["mathematical"], CMM, 295, 3, "cannot infer recursive list signature")
    r = data["adapted"]
    rejection(r["withoutParameters"], CMM, 937, 5, "pattern coverage unproved")
    # Each pinned Cmm theorem body starts one line after its header.
    # Closed records a concrete obligation, including internal quantifiers.
    expected = [(s["kind"], s["scope"] + s["name"], s["line"] + 1)
                for s in data["inventory"] if s["kind"] == "theorem"]
    found = [(s["kind"], s["key"], s["line"]) for s in r["closedClaims"] if s["file"] == CMM]
    if (len(expected) != 15 or found != expected or "claims" in r
            or any(s["file"] == CMM for s in r["openClaims"])):
        raise SystemExit(f"expected 15 ordered, unevaluated Cmm theorems on {t}")


def check(row, t, by_path):
    path = row["path"]
    label = f"{path} on {t}"
    data = row[t]
    r = data["adapted"]
    rejection(data["standard"], "library/basic_classes.lem", 55, 1,
              "structural equality needs a full predicate interpretation")
    if path.startswith(PPC):
        rejection(data["mathematical"], "library/list_extra.lem", 163, 3,
                  "expected a list parameter as the scrutinee")
    if UTILS in row["closure"]:
        rejection(data["supplied"], UTILS, 38, 5, "pattern coverage unproved")
    if t == "hol" and VALUE in row["closure"]:
        if data["upstream"] != {"phase": "type", "message": HOL_REJECTION}:
            raise SystemExit(f"changed compiler rejection in {label}")
        rejection(r, VALUE, 116, 1, "cannot infer mixed constrained binding")
        if "recovered" not in data:
            return
        r = data["recovered"]
        other = row["isabelle"]["adapted"]
        if r.get("certifiedWords") != RECOVERED or other.get("certifiedWords") != RECOVERED:
            raise SystemExit(f"incomplete public word certificates in {label}")
        if r.get("checkedSchemes") != other.get("checkedSchemes"):
            raise SystemExit(f"different recovered comparison to Isabelle in {label}")
        if path == VALUE:
            rejection(r["xorOnly"], VALUE, 159, 19,
                      'unavailable on the selected target: ["BitwiseCompatibility", "land"]')
    # HOL4 has no printed environment for a rejected root. In recovery mode
    # the comparison is explicitly against the Isabelle environment.
    reference = row["isabelle"] if "recovered" in data else data
    printed = set(reference["upstream"]["printedValues"])
    if any(name not in printed for _, _, name in data["selectedNames"]):
        raise SystemExit(f"selected declaration missing from the producer's environment in {label}")
    if path == LIGHT:
        check_light(data)
        return
    if r["phase"] != "ok":
        raise SystemExit(f"lost adapted link in {label}: {r}")
    if path == CMM:
        check_cmm(data, t)
    order = r["order"]
    if not r["separated"] or not r["rootJobs"]:
        raise SystemExit(f"unavailable name interpreted or empty root in {label}")
    positions = {p: i for i, p in enumerate(order)}
    for p in order:
        if any(positions[dep] >= positions[p] for dep in by_path[p]["closure"][1:]):
            raise SystemExit(f"dependencies out of order for {p} in {label}")
    exports = r["exports"]
    if [[x["index"], x["kind"], x["name"]] for x in exports] != data["selectedNames"]:
        raise SystemExit(f"changed selected clause or predicate occurrences in {label}")
    expected = SCHEMES.keys() & positions.keys()
    interfaces = r.get("checkedSchemes", {})
    if interfaces.keys() != expected:
        raise SystemExit(f"incomplete comparisons in {label}")
    if path in SCHEMES:
        check_schemes(path, r, reference["upstream"]["printedValues"])
    mode = "recovered" if "recovered" in data else "adapted"
    for dep in expected - {path}:
        if interfaces[dep] != by_path[dep][t][mode]["checkedSchemes"][dep]:
            raise SystemExit(f"changed installed interface of {dep} in {label}")
    if path == TYPES and t == "isabelle":
        rejection(r["withoutTypes"], TYPES, 1, 1,
                  'no active definition for ["MachineDefTypes", "compare_instruction_instance"]')
    if path == INSTRUCTION and t == "isabelle":
        rejection(r["withoutSearch"], INSTRUCTION, 426, 2, "cannot infer recursive list signature")
    module = owner(path)
    for x in exports:
        if x["resolved"] != [module, x["name"]] or not x["available"]:
            raise SystemExit(f"missing public export in {label}: {x}")
        if x["kind"] == "relation":
            sites = [s for s in r["installations"] if s["file"] == path and s["line"] == x["line"]
                     and s["scope"] == [module] and x["name"] in s["values"] and not s["foreign"]]
            if len(sites) != 1:
                raise SystemExit(f"missing predicate installation in {label}: {x}")
        elif not x["saved"] and (module, x["name"]) != ("MachineDefUtils", "fix"):
            raise SystemExit(f"lost checked body in {label}: {x}")
    for file, expected in ((CMM, "named_predicate_tree_measure"), (TYPES, "compare_instruction_instance")):
        if file in positions:
            typed = [s["unavailable"]["name"] for s in r["installations"]
                     if s["file"] == file and s["unavailable"]]
            if typed != [expected]:
                raise SystemExit(f"changed type-only interface of {file} in {label}")


def project_whole(row, target, ast, indices):
    """Join actual jobs to the target-selected declarations of the independently compared AST."""
    result = row[target]["whole"]
    if result["phase"] != "ok":
        return
    path = row["path"]
    active = set(indices)
    seen = set()
    for j, site in enumerate(result["root"]):
        i = site["decl"]
        if (site["job"] != j or i not in active or (j and i <= result["root"][j - 1]["decl"])
                or site["start"] < 0 or site["start"] >= site["stop"]
                or site["line"] < 1 or type(site["matched"]) is not bool):
            raise SystemExit(f"invalid root position in {path} on {target}: {site}")
        seen.add(i)
        (form, node), = ast[i].items()
        keys = []
        kinds = ["installation"]
        count = 0
        if form == "value":
            sub, = node["defn"]
            form += "." + sub
            clauses = [x for _, _, x in names(ast, [i])]
            count = len(clauses)
            keys = list(dict.fromkeys(clauses))
            if sub == "plain":
                kinds.append("definition")
        elif form == "relations":
            keys = [rel["name"] for rel in node["names"]]
            count = sum(1 + len(r["args"]) for r in node["rules"])
        elif form == "claim":
            kinds = ["claim"]
            keys = [node["name"]]
            count = 1
        elif form == "directive":
            (sub, body), = node["decl"].items()
            form += "." + sub
            if sub == "termRep":
                if "replacement" not in body["rhs"]:
                    raise SystemExit(f"unexpected term representation in {path}")
                count = 1
        elif form not in ("types", "spec"):
            raise SystemExit(f"unexpected issued declaration in {path}: {form}")
        if (site["kind"] not in kinds or site["operands"] != count or
                any([owner(path), key] not in site["keys"] for key in keys)):
            raise SystemExit(f"job differs from selected syntax in {path} on {target}: {site}")
        site["form"] = form
        if form.startswith("value."):
            definition = node["defn"][sub]
            bindings = definition["clauses"] if sub == "recursive" else [definition["binding"]]
            site["rhs"] = [next(iter(b["body"])) for b in bindings]
        elif form.startswith("directive."):
            site["subject"] = body["id"]
        elif form == "spec":
            site["subject"] = [node["name"]]
    # An ordinary val can update the namespace without issuing a job.
    # Neither these promises nor module actions are successful readings.
    result["noJob"] = [i for i in indices if i not in seen]
    if any(not ("spec" in ast[i] or "modules" in ast[i]) for i in result["noJob"]):
        raise SystemExit(f"missing selected declaration in {path} on {target}")


def collect_imports(result, path, closure, unique):
    """Record each distinct imported file report once and retain every context that used it."""
    order = result["order"]
    root = result["root"]
    imports = result.pop("imports")
    if (sorted(order) != sorted(closure) or order[-1] != path or not root
            or result["jobs"] != len(root) + len(imports)
            or type(result["certificate"]) is not bool or result["certificate"] is not result["allMatched"]
            or result["allMatched"] != (all(s["matched"] for s in root) and all(x[-1] for x in imports))):
        raise SystemExit(f"incomplete Whole history for {path}")
    grouped = {f: [] for f in order[:-1]}
    previous = 0
    for fi, j, kind, start, stop, ok in imports:
        if not previous <= fi < len(order) - 1 or type(ok) is not bool:
            raise SystemExit(f"invalid import position in {path}")
        previous = fi
        jobs = grouped[order[fi]]
        if j != len(jobs) or not 0 <= start < stop or kind not in ("definition", "claim", "installation"):
            raise SystemExit(f"invalid import job in {order[fi]}")
        jobs.append([kind, start, stop, ok])
    for f, jobs in grouped.items():
        variants = unique.setdefault(f, [])
        variant = next((v for v in variants if v["jobs"] == jobs), None)
        if variant is None:
            variant = dict(jobs=jobs, roots=[])
            variants.append(variant)
        variant["roots"].append(path)


def check_whole(row, target):
    """Require complete readings on the pin, including every imported job."""
    path = row["path"]
    data = row[target]
    result = data["whole"]
    if data["upstream"]["phase"] != "checked":
        if target != "hol" or VALUE not in row["closure"]:
            raise SystemExit(f"unexpected rejected example {path} on {target}")
        rejection(result, VALUE, 116, 1, "cannot infer mixed constrained binding")
        return
    if result["phase"] != "ok":
        raise SystemExit(f"lost Whole link for {path} on {target}: {result}")
    if not result["certificate"]:
        local = [j["line"] for j in result["root"] if not j["matched"]]
        imports = [(result["order"][f], j) for f, j, *_, ok in result["imports"] if not ok]
        raise SystemExit(f"missing Whole certificate for {path} on {target}, "
                         f"declined root lines {local}, imported jobs {imports}")
    if path == LIGHT:
        groups = [(j["line"], j["keys"], j["operands"]) for j in result["root"]
                  if j["form"] == "value.recursive" and j["line"] in (1322, 1329)]
        if groups != [(1322, [["Caml_typedef", "num_tv"]], 3), (1329, [["Caml_typedef", "shiftE"]], 2)]:
            raise SystemExit(f"changed OCaml Light list clauses on {target}: {groups}")


def whole_summary(rows):
    """Count only the written root. Imported scripts remain contextual and separate."""
    result = {}
    for t in TARGETS:
        imports, forms = {}, {}
        links = {"positive": {"linked": 0, "blocked": 0}, "rejected": {"linked": 0, "blocked": 0}}
        for row in rows:
            if row["group"] != "examples":
                continue
            check_whole(row, t)
            data = row[t]
            positive = data["upstream"]["phase"] == "checked"
            reading = data["whole"]
            group = links["positive" if positive else "rejected"]
            ok = reading["phase"] == "ok"
            group["linked" if ok else "blocked"] += 1
            if not ok:
                continue
            collect_imports(reading, row["path"], row["closure"], imports)
            if positive:
                for job in reading["root"]:
                    counts = forms.setdefault(job["form"], dict(jobs=0, matched=0))
                    counts["jobs"] += 1
                    counts["matched"] += job["matched"]
        expected = 511 if t == "hol" else 790
        if sum(form["jobs"] for form in forms.values()) != expected:
            raise SystemExit(f"changed positive example job count on {t}, expected {expected}")
        result[t] = dict(links=links, positiveRootForms=forms, imports=imports)
    return result
