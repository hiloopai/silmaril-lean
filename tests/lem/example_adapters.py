"""Additional whole-example policies and export checks for checkpoint.py."""

import json
import re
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


def replay(work, src, rows, refs, compiled, env, *, recover=False):
    examples = {r["path"]: r for r in rows if r["group"] == "examples"}
    manifest = work / "examples.json"
    requests = []
    for path, row in examples.items():
        specs = []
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
    modules = ["Library.Word.Compatibility.Recovery.Thms", "Standard.Cmm.Parameters.Defs", "Recursion.Spine.Search.Adapter",
               "Recursion.Nominal.Collect.Adapter", "Recursion.Nominal.Mutual.Adapter",
               "Recursion.Nominal.Predicate.Adapter"]
    run("lake", "build", "--wfail", *("+Silmaril.Logic.Lem." + name for name in modules))
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "-o", work / "tests/lem/examples/Recovery.olean", HERE / "examples/Recovery.lean", env=env)
    output = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 *compiled, "--run", HERE / "examples/Whole.lean", src, manifest,
                 "recover" if recover else "selected", env=env)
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
            examples[path][t]["adapted"] = data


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
    if r["phase"] != "ok":
        if path == LIGHT and r["phase"] == "link" and r["file"] == LIGHT and r["line"] >= 1548:
            return
        raise SystemExit(f"lost adapted link in {label}: {r}")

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
        elif path != LIGHT and not x["saved"] and (module, x["name"]) != ("MachineDefUtils", "fix"):
            raise SystemExit(f"lost checked body in {label}: {x}")
    for file, expected in ((CMM, "named_predicate_tree_measure"), (TYPES, "compare_instruction_instance")):
        if file in positions:
            typed = [s["unavailable"]["name"] for s in r["installations"]
                     if s["file"] == file and s["unavailable"]]
            if typed != [expected]:
                raise SystemExit(f"changed type-only interface of {file} in {label}")
