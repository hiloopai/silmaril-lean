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


def section(env, module):
    text, = re.findall(rf"^module {module} = struct\n(.*?)^end$", env, re.M | re.S)
    return text


def signatures(path, text):
    """Only these two value-only printed sections are read back as specifications."""
    vals = re.findall(r"^  val (\w+) : (.*?)(?=^  val |\Z)", text, re.M | re.S)
    count = {STORAGE: 45, INSTRUCTION: 74}[path]
    if len(vals) != count or len(dict(vals)) != count:
        raise ValueError(f"unexpected printed exports of {path}")
    modules = "Pervasives_extra MachineDefTypes MachineDefValue"
    if path == INSTRUCTION:
        modules += " MachineDefFreshIds"
    return f"open import {modules}\n" + "".join(f"val {n} : {' '.join(ty.split())}\n" for n, ty in vals)


def replay(work, src, rows, refs, compiled, env):
    examples = {r["path"]: r for r in rows if r["group"] == "examples"}
    manifest = work / "examples.json"
    requests = []
    for path, row in examples.items():
        stem = Path(path).stem
        spec = None
        for t in TARGETS:
            result, printed = refs[path, t]
            if result["phase"] == "checked":
                text = section(printed, stem[0].upper() + stem[1:])
                result["printedValues"] = re.findall(r"^  val (\S+) :", text, re.M)
                if t == "isabelle" and path in (INSTRUCTION, STORAGE):
                    spec = signatures(path, text)
        requests.append((row["closure"], spec))
    manifest.write_text(json.dumps(requests), encoding="utf-8")
    modules = ["Standard.Cmm.Parameters.Defs", "Recursion.Spine.Search.Adapter",
               "Recursion.Nominal.Collect.Adapter", "Recursion.Nominal.Mutual.Adapter",
               "Recursion.Nominal.Predicate.Adapter"]
    run("lake", "build", "--wfail", *("+Silmaril.Logic.Lem." + name for name in modules))
    output = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 *compiled, "--run", HERE / "examples/Whole.lean", src, manifest, env=env)
    expected = [(path, t) for path in examples for t in TARGETS]
    for (path, t), (root, (target, data)) in zip(expected, map(json.loads, output.splitlines()), strict=True):
        if (root, target) != (path, t):
            raise SystemExit(f"different example replay at {path} on {t}")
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


def check(row, t, by_path):
    path = row["path"]
    label = f"{path} on {t}"
    data = row[t]
    r = data["adapted"]
    if t == "hol" and VALUE in row["closure"]:
        if (r["phase"], r.get("file"), r.get("line")) != ("link", VALUE, 116):
            raise SystemExit(f"changed rejection of unimplemented HOL4 lxor in {label}")
        return
    printed = set(data["upstream"]["printedValues"])
    if any(name not in printed for _, _, name in data["selectedNames"]):
        raise SystemExit(f"selected declaration missing from the producer's environment in {label}")
    if r["phase"] != "ok":
        # These closures still need additional rules. Allow progress, but
        # reject a regression in the imports or ordinary Thread definitions.
        if r["phase"] == "link":
            if path == LIGHT and r["file"] == LIGHT and r["line"] >= 1322:
                return
            if path in (THREAD, SYSTEM) and r["file"] == THREAD and r["line"] >= 798:
                return
            if path == SYSTEM and r["file"] == SYSTEM:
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
    if path in (INSTRUCTION, STORAGE) and r["checkedSchemes"] != [x["name"] for x in exports]:
        raise SystemExit(f"missing printed scheme comparisons in {label}")
    stem = Path(path).stem
    owner = stem[0].upper() + stem[1:]
    for x in exports:
        if x["resolved"] != [owner, x["name"]] or not x["available"]:
            raise SystemExit(f"missing public export in {label}: {x}")
        if x["kind"] == "relation":
            sites = [s for s in r["installations"] if s["file"] == path and s["line"] == x["line"]
                     and s["scope"] == [owner] and x["name"] in s["values"] and not s["foreign"]]
            if len(sites) != 1:
                raise SystemExit(f"missing predicate installation in {label}: {x}")
        elif path != LIGHT and not x["saved"] and (owner, x["name"]) != ("MachineDefUtils", "fix"):
            raise SystemExit(f"lost checked body in {label}: {x}")
    for file, expected in ((CMM, "named_predicate_tree_measure"), (TYPES, "compare_instruction_instance")):
        if file in positions:
            typed = [s["unavailable"]["name"] for s in r["installations"]
                     if s["file"] == file and s["unavailable"]]
            if typed != [expected]:
                raise SystemExit(f"changed type-only interface of {file} in {label}")
