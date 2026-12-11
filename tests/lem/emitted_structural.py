"""Read the assertions of the complete Maybe dependency chain from the two kernels."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
import shutil

from check import HERE, run
from structural_native import emit
import emitted_schemas

MODULES = ["bool", "basic_classes", "function", "maybe"]
CLAIMS = ["bool", "basic_classes", "maybe"]
TEMPLATES = HERE / "emitted"


def hol4(out, hol, replace_once, statements=()):
    rows = []
    for name in CLAIMS:
        theory = f"lem_{name}Auxiliary"
        path = out / f"{theory}Script.sml"
        text = replace_once(path.read_text(), "open lemLib;", "")
        start = f'val _ = new_theory "{theory}"'
        simps = "ordering_cases_def, orderingIsLess_def, orderingIsEqual_def" if name == "basic_classes" else ""
        code = (TEMPLATES / "observe.sml").read_text() + f"\nval lem_assertion = assertion [{simps}]\n"
        if name == "basic_classes":
            code += (TEMPLATES / "branches.sml").read_text()
        text = replace_once(text, start, start + "\n" + code)
        extra = emitted_schemas.hol4(statements) if statements and name == "maybe" else ""
        path.write_text(replace_once(text, "val _ = export_theory()",
                                     extra + "val _ = TextIO.closeOut out\nval _ = export_theory()"))
        run(hol / "bin/Holmake", "-I", hol / "src/sort", f"{theory}Theory.uo", cwd=out)
        rows.extend((out / "readback").read_text().splitlines())
    return rows


def isabelle(out, statements=()):
    theories = [f"Lem_{name}Auxiliary" for name in CLAIMS]
    labels = [f"{thy}.{name}" for thy in theories
              for name in re.findall(r"^lemma (\w+)\s*:", (out / f"{thy}.thy").read_text(), re.M)]
    (out / "Readback.ML").write_bytes((TEMPLATES / "Readback.ML").read_bytes())
    (out / "Branches.thy").write_bytes((TEMPLATES / "Branches.thy").read_bytes())
    (out / "ROOT").write_text("session LemEmitted = HOL +\n  theories Claims\n")
    extra = emitted_schemas.isabelle(out, statements) if statements else ""
    prologue = 'ML_file "Schema.ML"\n' if extra else ""
    schemas = " @ map schema @{thms " + extra + "}" if extra else ""
    (out / "Claims.thy").write_text(
        "theory Claims imports Branches begin\n" + prologue +
        r'ML_val \<open>Readback.write (map (Readback.claim @{context} @{thms ordering_cases_def})'
        ' @{thms ' + " ".join(labels) + "}" + schemas + r')\<close>' + "\nend\n")
    run("isabelle", "build", "-c", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false", "-D", out)
    return (out / "readback").read_text().splitlines()


def kernel_values(out, target, rows):
    """The untrusted reader contributes literal data only."""
    fields = [row.split(" ") for row in rows]
    data = (out / "equations").read_bytes()
    print(target, "equations", hashlib.sha256(data).hexdigest(), flush=True)
    sides = [line.split(" ") for line in data.decode("utf-8").splitlines()]
    count = 17 if target == "hol" else 13
    if len(sides) != 2 * count:
        raise ValueError("Incomplete native equation readback")
    pairs = [f"({json.dumps(l)}, {json.dumps(r)})" for l, r in zip(sides[::2], sides[1::2])]
    path = out / "NativeFields.lean"
    path.write_text(f"""module
public import Silmaril.Logic.Lem.Surface.Defs
@[expose] public section
namespace NativeFields
def target : Silmaril.Logic.Lem.Surface.Target := .{target}
def booleans : List (List String) := {json.dumps(fields[:22])}
def ordering : List (List String) := {json.dumps(fields[22:31])}
def options : List (List String) := {json.dumps(fields[31:])}
def optionEquations : List (List String × List String) := [{", ".join(pairs[:-6])}]
def orderEquations : List (List String × List String) := [{", ".join(pairs[-6:])}]
end NativeFields
""")
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    run(*lean, f"--root={out}", "-o", path.with_suffix(".olean"), path)
    search = os.pathsep.join(filter(None, [str(out), os.getenv("LEAN_PATH")]))
    for name in ("NativeValues", "NativeBranches"):
        path = out / (name + ".lean")
        shutil.copyfile(TEMPLATES / path.name, path)
        run(*lean, f"--root={out}", "-o", path.with_suffix(".olean"), path,
            env=dict(os.environ, LEAN_PATH=search))
    print(f"{target} kernel checked 54 native values and {count} equations", flush=True)


def kernel_bool(src, out, target, rows):
    # The only data embedded in the theorem are the original source
    # and actual readbacks. Check the ordered labels as well as the answers.
    source = json.dumps((src / "library/bool.lem").read_text())
    path = out / "BoolReadback.lean"
    path.write_text(f"""module
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Replay
import all Init.Data.String.Modify
meta import Lean.Util.CollectAxioms
open Silmaril.Logic.Lem Standard VerifiedTargets.Emitted
open scoped Shallow
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
lem_file files "library/bool.lem" => {source}
theorem eligible : (Standard.linkFiles .{target} files.val).toOption.isSome := by lem_rfl
def linked := files.standard .{target} eligible
theorem replay : Standard.linkSources .{target} _ = .ok linked := files.standard_ok eligible
def rows : List Fields := {json.dumps([line.split(" ") for line in rows])}
def check (xs : Fields) : Option Bool :=
  let k := ["Bool", xs[3]?.getD ""]
  if h : (linked.development.claim? k).isSome then
    (Boolean.result? linked (Shallow.namedClaim linked.development k h) xs).map Subtype.val
  else none
theorem names : rows.map (·[3]?) = linked.development.claims.map (fun q => q.key.getLast?) := by lem_rfl
theorem matchesAll : rows.map check = List.replicate 22 (some true) := by decide +kernel
run_elab do
  for decl in [``matchesAll, ``names, ``replay] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {{ax}}"
""")
    run("lake", "env", "lean", "-s", "524288", "-DwarningAsError=true", path)
    print(f"{target} kernel checked every Boolean readback against the complete pinned Bool module", flush=True)


def kernel_maybe(src, work, native, jobs):
    """Share the checked parses and the schema proofs between both target readbacks."""
    from shallow import maybe

    source = work / "source"
    source.mkdir()
    maybe.generate(source, src / "library")
    maybe.replay(source, jobs)

    compare_batches(source, native, jobs)


def compare_batches(source, native, jobs):
    """Use separate kernel processes to release conversion memory between groups."""
    parts = {"Prefix": "test parsed prefixCheck",
             **{f"Part{i}": f"testPart parsed {i}" for i in range(6)}}

    def compile_module(task):
        out, name = task
        print("Checking", out.name, name, flush=True)
        path = out / (name + ".lean")
        if name in parts:
            path.write_text(f"""module
public import Compared
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Shallow
public theorem checked{name} {{ss}} (parsed : Elaboration.parseSources ss = .ok AST.inputs) :
    {parts[name]} = some true := by lem_rfl
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
""")
        else:
            shutil.copyfile(TEMPLATES / path.name, path)
        search = os.pathsep.join(filter(None, [str(out), str(source), os.getenv("LEAN_PATH")]))
        run("lake", "env", "lean", "-s", "524288", "-DwarningAsError=true", "-DautoImplicit=false",
            f"--root={out}", "-o", path.with_suffix(".olean"), path, env=dict(os.environ, LEAN_PATH=search))

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for names in (["Compared"], parts, ["Discharged"], ["Consumers"]):
            list(pool.map(compile_module, ((out, name) for name in names for out in native.values())))
        checks = {"hol": "HOL4Batch", "isabelle": "IsabelleBatch"}
        list(pool.map(compile_module, ((out, checks[target]) for target, out in native.items())))
        list(pool.map(compile_module, ((out, "SchemaBatch") for out in native.values())))
    for target in native:
        print(target, "kernel checked 54 expression comparisons, 58 source obligations and"
              " one aligned model satisfying every imported equation and all 54 readbacks."
              " Checked all four polymorphic readbacks in the target family.", flush=True)


def retain(output, source, native):
    """Keep the proof modules and data, excluding the generated native theories."""
    output.mkdir(parents=True)
    shutil.copytree(source, output / "source")
    for target, folder in native.items():
        dest = output / target
        dest.mkdir()
        for path in folder.glob("*.lean"):
            if path.with_suffix(".olean").is_file():
                for suffix in [".lean", ".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
                    artifact = path.with_suffix(suffix)
                    if artifact.is_file():
                        shutil.copyfile(artifact, dest / artifact.name)
        for name in ["all", "equations", "schemas"]:
            shutil.copyfile(folder / name, dest / name)


def check(src, work, hol, isa, kernel, replace_once, whole=False, jobs=1, output=None):
    if kernel:
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Shallow.Replay")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(work), env.get("LEAN_PATH")]))
    native = {}
    for target, flag, enabled in [("hol", "-hol", hol), ("isabelle", "-isa", isa)]:
        if not enabled:
            continue
        out = work / (target + "_structural")
        out.mkdir()
        emit(src, out, flag, MODULES, "auto")
        goals = emitted_schemas.goals(src, out, target) if whole else ()
        rows = hol4(out, hol, replace_once, goals) if target == "hol" else isabelle(out, goals)
        if whole:
            emitted_schemas.collect(out, target, rows[54:])
            rows = rows[:54]
        path = out / "all"
        path.write_text("\n".join(rows) + "\n")
        print(target, "structural readback", hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
        result = run("lake", "env", "lean", "-DwarningAsError=true", "--run", TEMPLATES / "Structural.lean",
                     target, src, path, env=env, text=True)
        print(result.strip(), flush=True)
        kernel_values(out, target, rows)
        native[target] = out
        if kernel:
            kernel_bool(src, out, target, rows[:22])
    if whole:
        run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Tests")
        kernel_maybe(src, work, native, jobs)
        if output:
            retain(output, work / "source", native)
