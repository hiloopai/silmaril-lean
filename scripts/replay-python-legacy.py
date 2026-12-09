# SPDX-License-Identifier: MIT
"""Replay the pinned Python corpus in the fixed or opt-in seeded profiles."""
import argparse
import ast
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
import sys
import tokenize
import warnings

PIN = "b7ff99372dd24845cf84e58c96b877f15764b276"
LOCAL_IMPORT_PROGRAM = "original/k-python/programs/testimport1.py"
LOCAL_IMPORT_SUPPORT = "original/k-python/programs/module1.py"
LOCAL_IMPORT_HASHES = {
    LOCAL_IMPORT_PROGRAM: "4cd6b4d674371502d1da7668ddf371ff74fcba290834d566dec3a952d01500a4",
    LOCAL_IMPORT_SUPPORT: "5a361ff4a8804de1551efd8d6e56a444d97ffe19a9e29e7ed5a524b0da464014",
}

PACKAGE_IMPORT_PROGRAM = "original/k-python/programs/testimport2.py"
PACKAGE_IMPORT_PARENT = "original/k-python/programs/package1/__init__.py"
PACKAGE_IMPORT_CHILD = "original/k-python/programs/package1/module2.py"
COLD_IMPORT_PROGRAM = "original/k-python/programs/testimport3.py"
COLD_IMPORT_CHILD = "original/k-python/programs/package1/module3.py"
PACKAGE_IMPORT_HASHES = {
    PACKAGE_IMPORT_PROGRAM: "916a2b2963e33a14931496bcd2a331995e6c8cec2a6201cf9687f6e12baa4c22",
    PACKAGE_IMPORT_PARENT: "25c6948c0dc0f3f3d3b3b45af61f8ef9545a31b75f1f6b65d2b66f6d9d1cbe65",
    PACKAGE_IMPORT_CHILD: "0e45b5702b4e0839b353237e2457a56103c91178b59d8fd778ba58d7e39140c2",
    COLD_IMPORT_CHILD:
        "93d7a08cff0aa53e5b14d708d83a2c7d38da98d417a6969c751b4374293517f9",
}
COLD_IMPORT_HASHES = {
    COLD_IMPORT_PROGRAM: "267a768310501aed60528563b150fbb909cbe51f507cf73929dff6a2bf129b4e",
    PACKAGE_IMPORT_PARENT: PACKAGE_IMPORT_HASHES[PACKAGE_IMPORT_PARENT],
    COLD_IMPORT_CHILD: PACKAGE_IMPORT_HASHES[COLD_IMPORT_CHILD],
}

PREAMBLE = """
module
import Lean.Data.Json
import Batteries.Data.Except
import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms
meta import Lean.Data.Json
meta import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
meta import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
meta import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LocalModules.Defs
meta import Silmaril.Languages.Python.Source.Syntax.Defs
meta import Silmaril.Languages.Python.Core.Closure.Defs
meta import Silmaril.Languages.Python.Core.Closure.Executor.Defs
meta import Silmaril.Languages.Python.Core.Module.SeededCall.Defs
meta import Silmaril.Languages.Python.Core.Module.Functions.Defs

set_option maxRecDepth 4096
set_option maxHeartbeats 0

open Lean Silmaril.Languages.Python
open Compile.ModuleEntry.Functions
open Compile.ModuleEntry.Functions.Run

"""

FIXED = """
private def heapView (heap : Core.Closure.Heap) : Json :=
  toJson ((List.range heap.next).map (fun n => (heap.contents n).map reprStr))

private def ordinaryView {source : Source.Module} (compiled : Compiled source) (names : List String) : Json :=
  let (_, state) := runPrefix compiled.table 4096 (.ready (seed .empty) compiled.instructions)
  match state with
  | .finished session completion => Json.mkObj [
    ("completion", toJson (reprStr completion)),
    ("globals", toJson (names.map (fun name => (name, (session.globals name).map reprStr)))),
    ("heap", heapView session.heap)]
  | _ => Json.mkObj [("completion", toJson ("step budget" : String))]

private def seededView {source : Source.Module} (compiled : Compiled source)
    (space : Core.Module.SeededCall.Namespace) : Json :=
  let observed := Seeded.run space compiled
  Json.mkObj [
    ("completion", toJson (reprStr observed.completion)),
    ("globals", toJson (observed.residual.moduleGlobals.map (fun (name, value) => (name, reprStr value)))),
    ("calls", toJson (observed.calls.map (fun event =>
      (event.callee, reprStr event.observation.result, event.observation.caught.isSome)))),
    ("heap", heapView observed.heap)]

private def profiles {source : Source.Module} (compiled : Compiled source) (names : List String) :
    List (String × Json) :=
  [("ordinary", ordinaryView compiled names),
   ("seeded_empty", seededView compiled .empty),
   ("legacy_builtin", seededView compiled (Seeded.legacySeed .builtin)),
   ("legacy_preamble", seededView compiled (Seeded.legacySeed .preamble))]
"""

SUPPLEMENTAL = """
open Core.Module.SeededCall (Bindings Namespace)

private def stock (placement : Seeded.SeedPlacement) : Namespace :=
  let base := Seeded.linkedClassSeed (Seeded.legacySeed placement) (Core.Text.ofString "__main__")
  let extra : Bindings := [
    ("Exception", .exceptionClass .exception), ("TypeError", .exceptionClass .typeError),
    ("ValueError", .exceptionClass .valueError), ("KeyError", .exceptionClass .keyError),
    ("IndexError", .exceptionClass .indexError), ("RuntimeError", .exceptionClass .runtimeError),
    ("SyntaxError", .exceptionClass .syntaxError),
    ("ImportError", .exceptionClass .importError), ("ModuleNotFoundError", .exceptionClass .moduleNotFoundError),
    ("StopIteration", .exceptionClass .stopIteration), ("NameError", .exceptionClass .nameError),
    ("UnboundLocalError", .exceptionClass .unboundLocalError), ("AttributeError", .exceptionClass .attributeError),
    ("ZeroDivisionError", .exceptionClass .zeroDivisionError), ("OverflowError", .exceptionClass .overflowError),
    ("int", .builtin .int), ("float", .builtin .float), ("bool", .builtin .bool), ("str", .builtin .str),
    ("tuple", .builtin .tuple), ("list", .builtin .list), ("dict", .builtin .dict), ("set", .builtin .set),
    ("len", .builtin .len), ("eval", .builtin .eval), ("exec", .builtin .exec), ("super", .builtin .super), ("range", .builtin .range),
    ("print", .builtin .print),
    ("ord", .builtin .ord), ("bytes", .builtin .bytes), ("isinstance", .builtin .isinstance),
    ("callable", .builtin .callable), ("hasattr", .builtin .hasattr), ("issubclass", .builtin .issubclass),
    ("iter", .builtin (.iterator .iter)), ("next", .builtin (.iterator .next)),
    ("object", .stockObjectClass), ("type", .stockTypeClass)]
  Seeded.stockSliceSeed { base with builtins := base.builtins ++ extra }

private def withHelpers (placement : Seeded.SeedPlacement) : Namespace :=
  let base := stock placement
  let extra : Bindings := [
    ("___assertTrue", .helper .assertTrue), ("___assertFalse", .helper .assertFalse),
    ("___assertIs", .helper .assertIs), ("___assertIsNot", .helper .assertIsNot),
    ("___assertIn", .helper .assertIn), ("___assertNotIn", .helper .assertNotIn),
    ("___assertFail", .helper .assertFail)]
  match placement with
  | .builtin => { base with builtins := base.builtins ++ extra }
  | .preamble => { base with moduleGlobals := base.moduleGlobals ++ extra }

private def result {source : Source.Module} (compiled : Compiled source) (space : Namespace) : Json :=
  let key name : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
  let mapping := Core.Closure.namespaceDictionaryData
    [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))), (key "__build_class__", .buildClass)]
  let (identity, heap) := Core.Closure.Heap.empty.allocate mapping
  toJson (reprStr (Seeded.runWithFrameBuiltins space compiled heap ⟨identity.address⟩).completion)

private def profiles {source : Source.Module} (compiled : Compiled source) (_names : List String) :
    List (String × Json) :=
  [("stock_builtin", result compiled (stock .builtin)),
   ("stock_preamble", result compiled (stock .preamble)),
   ("stock_helpers_builtin", result compiled (withHelpers .builtin)),
   ("stock_helpers_preamble", result compiled (withHelpers .preamble))]
"""

REPLAY = """
private def replay (path : String) (source : Source.Module) (names : List String)
    (inputs packages : List LocalModules.Input)
    (cold : Option (LocalModules.Input × LocalModules.Input)) : IO Unit := do
  let manifest ← if inputs.isEmpty && packages.isEmpty && cold.isNone then pure none else do
    let checked := match cold with
      | none => LocalModules.Manifest.check inputs packages
      | some (parent, child) => LocalModules.Manifest.checkCold parent child
    let some manifest := checked | throw (IO.userError "invalid local module manifest")
    pure (some manifest)
  let data := match compileWithLocalModules source manifest with
    | .error _ => Json.mkObj [("compiler", toJson ("rejected" : String))]
    | .ok compiled => Json.mkObj (("compiler", toJson ("admitted" : String)) :: profiles compiled names)
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson path), ("data", data)]).compress)
"""



def inputs(upstream):
    python_root = upstream / "tests/python"
    report = json.loads((python_root / "reports/sospython.json").read_text())["results"]
    other_report = json.loads((python_root / "reports/cpython37.json").read_text())["results"]
    assert len(report) == 536 and set(report) == set(other_report)
    return python_root, sorted(report)


def write_manifest(upstream, output):
    root, identifiers = inputs(upstream)
    manifest = "".join(
        f"{hashlib.sha256((root / 'programs' / item).read_bytes()).hexdigest()}  tests/python/programs/{item}\n"
        for item in identifiers
    )
    output.write_text(manifest, encoding="utf-8")
    print("manifest sha256", hashlib.sha256(manifest.encode()).hexdigest(), flush=True)


def run_batch(repository, preamble, text):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Replay.lean"
        path.write_text(preamble + "\n" + "\n".join(text), encoding="utf-8")
        run = subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", str(path)],
            cwd=repository, capture_output=True, text=True, check=False, timeout=240,
        )
        if run.returncode:
            raise RuntimeError(run.stdout + run.stderr)
        rows = [json.loads(line.removeprefix("PY_REPLAY ")) for line in run.stdout.splitlines()
                if line.startswith("PY_REPLAY ")]
        assert len(rows) == len(text), (len(rows), len(text), run.stdout, run.stderr)
        return {row["path"]: row["data"] for row in rows}


def verify_sources(root, hashes):
    for identifier, expected in hashes.items():
        actual = hashlib.sha256((root / "programs" / identifier).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"{identifier}: expected SHA-256 {expected}, received {actual}")


def support_ast(root, emitter, identifier):
    with tokenize.open(root / "programs" / identifier) as source:
        text = source.read()
    support = ast.parse(text, filename=identifier, feature_version=(3, 7))
    _, marker, lean = emitter["emit"](support, text).partition("public def pythonSource")
    assert marker
    return lean.replace(" : Module ", " : Source.Module ", 1)


def local_import_support(root, emitter):
    """Build the explicit flat-module recipe from its unchanged pinned sources."""
    verify_sources(root, LOCAL_IMPORT_HASHES)
    return support_ast(root, emitter, LOCAL_IMPORT_SUPPORT)


def package_import_support(root, emitter):
    """Link the unchanged consumer and leaf under an explicit prepared package."""
    verify_sources(root, PACKAGE_IMPORT_HASHES)
    return support_ast(root, emitter, PACKAGE_IMPORT_CHILD)


def replay(repository, upstream, mode, jobs):
    root, identifiers = inputs(upstream)
    preamble = PREAMBLE + (FIXED if mode == "fixed" else SUPPLEMENTAL) + REPLAY
    emitter = runpy.run_path(str(repository / "tools/python-source/source_ast.py"))
    support = local_import_support(root, emitter)
    package_child = package_import_support(root, emitter)
    verify_sources(root, COLD_IMPORT_HASHES)
    cold_parent = support_ast(root, emitter, PACKAGE_IMPORT_PARENT)
    cold_child = support_ast(root, emitter, COLD_IMPORT_CHILD)
    snippets, finished = [], {}
    warnings.simplefilter("ignore", SyntaxWarning)
    for identifier in identifiers:
        path = root / "programs" / identifier
        try:
            with tokenize.open(path) as source:
                text = source.read()
            parsed = ast.parse(text, filename=identifier, feature_version=(3, 7))
            code = emitter["emit"](parsed, text)
        except (SyntaxError, UnicodeError, emitter["UnsupportedSyntax"]) as error:
            finished[identifier] = {"compiler": "intake rejected", "reason": str(error)}
            continue
        _, marker, source = code.partition("public def pythonSource")
        assert marker
        names = {node.id for node in ast.walk(parsed) if isinstance(node, ast.Name)}
        quote = emitter["quote"]
        index = len(snippets)
        linked_source = ""
        manifest = "[]"
        packages = "[]"
        cold = "none"
        if identifier == LOCAL_IMPORT_PROGRAM:
            names.update(node.asname or node.name for node in ast.walk(parsed) if isinstance(node, ast.alias))
            linked_source = f"private def support_{index}{support}\n"
            manifest = f"[⟨{quote('module1')}, {quote(LOCAL_IMPORT_SUPPORT)}, support_{index}⟩]"
        elif identifier == PACKAGE_IMPORT_PROGRAM:
            linked_source = f"private def support_{index}{package_child}\n"
            manifest = f"[⟨{quote('package1.module2')}, {quote(PACKAGE_IMPORT_CHILD)}, support_{index}⟩]"
            # The original package initializer requires a relative import cycle.
            # Its scalar exports are supplied explicitly as the prepared interface.
            parent_exports = '⟨[.assign "x" (.integer 5), .assign "y" (.integer 5)]⟩'
            packages = f"[⟨{quote('package1')}, {quote(PACKAGE_IMPORT_PARENT)}, {parent_exports}⟩]"
        elif identifier == COLD_IMPORT_PROGRAM:
            linked_source = f"private def parent_{index}{cold_parent}\nprivate def child_{index}{cold_child}\n"
            cold = (f"(some (⟨{quote('package1')}, {quote(PACKAGE_IMPORT_PARENT)}, parent_{index}⟩, "
                    f"⟨{quote('package1.module3')}, {quote(COLD_IMPORT_CHILD)}, child_{index}⟩))")
        snippets.append(
            f"section\nopen Source\n{linked_source}"
            f"private def source_{index}{source.replace(' : Module ', ' : Source.Module ', 1)}\n"
            f"#eval replay {quote(identifier)} source_{index} {emitter['lean_list'](map(quote, sorted(names)))} "
            f"{manifest} {packages} {cold}\nend\n"
        )
    chunks = [snippets[i:i + 10] for i in range(0, len(snippets), 10)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for rows in pool.map(lambda batch: run_batch(repository, preamble, batch), chunks):
            finished.update(rows)
    assert len(finished) == len(set(identifiers))
    payload = {
        "revision": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repository, text=True).strip(),
        "cases": finished,
    }
    return payload


def summarize(payload, mode):
    rows = payload["cases"].values()
    counts = Counter(row["compiler"] for row in rows)
    print(payload["revision"], dict(counts))
    admitted = [row for row in rows if row["compiler"] == "admitted"]
    if mode == "fixed":
        for profile in ("ordinary", "seeded_empty", "legacy_builtin", "legacy_preamble"):
            normal = "Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Completion.normal"
            if profile != "ordinary":
                normal = "Except.ok ()"
            print(profile, sum(row[profile]["completion"] == normal for row in admitted), "normal")
    else:
        for profile in ("stock_builtin", "stock_preamble", "stock_helpers_builtin", "stock_helpers_preamble"):
            normal = sum(row[profile] == "Except.ok ()" for row in admitted)
            missing = Counter(match[1] for row in admitted
                              if (match := re.search(r'\.nameError "([^"\n]+)"', row[profile])))
            print(profile, normal, "normal,", sum(missing.values()), "missing names", dict(sorted(missing.items())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--profile", choices=("fixed", "supplemental"), default="fixed")
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 6))
    args = parser.parse_args()
    if sys.implementation.name != "cpython" or sys.version_info[:3] != (3, 13, 5):
        parser.error("the replay uses CPython 3.13.5")
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(args.upstream), "status", "--porcelain",
                                     "--untracked-files=no", "--", "tests/python"], text=True)
    if revision != PIN or dirty:
        parser.error(f"upstream must be a clean checkout of {PIN}")
    if args.manifest:
        write_manifest(args.upstream, args.manifest)
    payload = replay(args.repository, args.upstream, args.profile, args.jobs)
    args.output.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    summarize(payload, args.profile)


if __name__ == "__main__":
    main()
