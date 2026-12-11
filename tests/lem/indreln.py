#!/usr/bin/env python3
"""Compare scheduled modes against the pinned Lem backends and generated OCaml."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, URL, fetch, run
from coverage import compiled_libraries, driver_environment, reference


RUNNER = r"""
let rec peano = function 0 -> Together.Z | n -> Together.S (peano (n-1))
let rec integer = function Together.Z -> 0 | Together.S n -> 1 + integer n
let get rows = match rows with [x] -> integer x | _ -> failwith "expected singleton"
let () =
  List.iter (fun b ->
    let xs = Plain.rows b in
    Printf.printf "%b %s\n" b (String.concat "," (List.map string_of_bool xs))
  ) [false;true];
  for a = 0 to 9 do
    for b = 0 to 9 do
      let x = peano a and y = peano b in
      Printf.printf "%d %d %d %d\n" a b (get (Together.addRows x y)) (get (Together.mulRows x y))
    done
  done
"""


def check_proofs(proof, env=None):
    audit = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                proof, text=True, env=env)
    reports = re.findall(r"depends on axioms: \[([^\]]*)\]", audit)
    if len(reports) != 2 or any(a.strip() not in {"Classical.choice", "Quot.sound", "propext"}
                                for report in reports for a in report.split(",")):
        raise ValueError("unexpected kernel dependencies in pinned source proofs")


def certify(work, original, bools):
    """Kernel-check both original byte strings with the one-line import facade."""
    proof = work / "Predicates.lean"
    proof.write_text(f"""module
import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Literal
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Replay

open Silmaril.Logic.Lem Shallow Indreln.Examples.Arithmetic.Literal
set_option maxRecDepth 16384
set_option Elab.async false

def sources {{ss}} (_ : Parsed ss) := ss
example : sources original = [("indreln2.lem", {json.dumps(original.decode(), ensure_ascii=False)})] := rfl
lem_file bools "bool.lem" => {json.dumps(bools.decode(), ensure_ascii=False)}
def batch := (original.append prelude).append bools
theorem hol_pin : Verified batch .hol := verified batch .hol (by lem_rfl) (by lem_rfl)
theorem isa_pin : Verified batch .isabelle := verified batch .isabelle (by lem_rfl) (by lem_rfl)
#print axioms hol_pin
#print axioms isa_pin
""")
    check_proofs(proof)
    print("Kernel proved both final-world results with the original arithmetic and complete Bool files.")


def compare(work, remote):
    src = fetch(work, remote)
    env = dict(os.environ, LEMLIB=str(src / "library"))
    original = (src / "tests/backends/indreln2.lem").read_bytes()
    (work / "indreln2.lem").write_bytes(original)
    split = re.sub(r"^\[(add|mul) : (.*)\]", r"[\1 : \2; \1Rows : input -> input -> output -> list]",
                   original.decode(), flags=re.M)
    (work / "split.lem").write_text(split)
    add, mul = split.split("\nindreln\n")
    header, rules = mul.split("\n", 1)
    (work / "together.lem").write_text(add.replace("\nadd0", "\nand " + header + "\nadd0") + "and\n" + rules)

    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Literal",
        "+Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests", "+Silmaril.Logic.Lem.Standard.Thms")
    certify(work, original, (src / "library/bool.lem").read_bytes())
    lean = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
               "--run", HERE / "Indreln.lean", work, src / "library/bool.lem",
               env=driver_environment(work))
    run("make", "ocaml-libs", cwd=src / "library", env=env)
    run("make", "extract_zarith", cwd=src / "ocaml-lib")

    def emit(name, *flags, error=None):
        p = subprocess.run([src / "lem", *flags, name + ".lem"],
                           cwd=work, env=env, capture_output=True, text=True)
        if error is None:
            p.check_returncode()
        elif p.returncode == 0 or error not in p.stderr:
            raise ValueError(f"unexpected converter result for {name}\n{p.stderr}")

    emit("indreln2", "-hol", "-isa", "-ocaml")
    for name, marker, step in [
        ("Indreln2.thy", "inductive ", r"mul m n p \<and> add p m q ==> mul m (S n) q"),
        ("indreln2Script.sml", "Hol_reln", r"(mul m n p /\ add p m q) ==> mul m (S0 n) q"),
    ]:
        text = " ".join((work / name).read_text().split())
        if text.count(marker) != 2 or "nat0" not in text or step not in text:
            raise ValueError(f"unexpected predicate translation in {name}")
    print("Reconstructed both original predicates in both final worlds with pinned Bool and an import facade. Rejected both changed rules.")

    emit("split", "-ocaml", error="relation missing: add")
    emit("join", "-ocaml", error="type mismatch: mk_app")
    emit("optional", "-ocaml", error="No translation for relation Join")
    emit("plain", "-ocaml", "-hol", "-isa")
    emit("together", "-ocaml")
    (work / "runner.ml").write_text(RUNNER)
    lib = src / "ocaml-lib/_build_zarith"
    run("ocamlfind", "ocamlopt", "-package", "zarith", "-linkpkg", "-I", lib,
        "-I", lib / "num_impl_zarith", lib / "extract.cmxa", "indreln2.ml", "plain.ml",
        "together.ml", "runner.ml", "-o", "runner", cwd=work)
    native = run(work / "runner", cwd=work)
    if len(native.splitlines()) != 102 or lean != native:
        raise ValueError("Lean and OCaml observations differ")
    print("Matched both Boolean lists, their first choices and 200 arithmetic answers with structural and scheduled witnesses.")
    print("Pinned converter rejected split arithmetic modes, the option join and the distinct witness join.")


def guarded(work, remote, target):
    """Link with the guarded list adapter. No noncomputable value is run."""
    src = fetch(work, remote)
    root = "tests/backends/indreln2.lem"
    run("make", "bin/lem", cwd=src)
    checked, _ = reference(src, root, target)
    names = checked.get("modules", [])
    if not checked.get("emitted") or len(names) != 29 or len(set(names)) != 29 or "Indreln2" not in names:
        raise ValueError("incomplete reference environment or failed emission")
    inputs = [src / root, *(src / "library" / (name.lower() + ".lem") for name in names if name != "Indreln2")]
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Linked",
        "+Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered",
        "+Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter", "+Silmaril.Logic.Lem.Library.Word.Configuration.Thms")
    env = driver_environment(work)
    module = Path("tests/lem/library/words/Logical.lean")
    output = work / module.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    lean = ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false"]
    run(*lean, "-o", output, module, env=env)
    result = run(*lean, *compiled_libraries(), "--run", HERE / "IndrelnImports.lean",
                 target, *inputs, env=env, text=True)
    print(result.strip())


def certify_scope(work, env, lines, rules):
    """Close the source and layout equations with only the 23 required local types."""
    module = Path("tests/lem/indreln/JdomEB.lean")
    output = work / module.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "-o", output, module, env=env)
    # Inclusive source line numbers at the checkout pin. No imports or replacement definitions.
    spans = [(5, 5), (10, 63), (74, 77), (93, 95), (106, 109), (127, 130), (234, 243), (257, 276)]
    local = b"".join(line for first, last in spans for line in lines[first - 1:last])
    proof = work / "LocalJdomEB.lean"
    proof.write_text(f"""module
import tests.lem.indreln.JdomEB
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Replay

open Silmaril.Logic.Lem Shallow Indreln.JdomEB
set_option maxRecDepth 65536
set_option Elab.async false
lem_file input "caml_typedef.lem" => {json.dumps((local + rules).decode(), ensure_ascii=False)}
theorem hol_pin : Verified input .hol := verified input .hol (by lem_rfl) (by lem_rfl) (by lem_rfl)
theorem isa_pin : Verified input .isabelle := verified input .isabelle (by lem_rfl) (by lem_rfl) (by lem_rfl)
#print axioms hol_pin
#print axioms isa_pin
""", encoding="utf-8")
    check_proofs(proof, env)
    print("Kernel proved JdomEB linking, realization and all nine field layouts with 23 local types on both targets.")


def scope(work, remote):
    from checkpoint import compiled_standard

    src = fetch(work, remote)
    root = "examples/ocaml_light/caml_typedef.lem"
    run("make", "bin/lem", cwd=src)
    lines = (src / root).read_bytes().splitlines(keepends=True)
    focused = work / "caml_typedef.lem"
    rules = b"".join(lines[1475:1532])
    focused.write_bytes(b"".join(lines[:304]) + rules)
    names = None
    for target in ("hol", "isabelle"):
        checked, _ = reference(src, root, target)
        modules = checked.get("modules", [])
        if not checked.get("emitted") or len(set(modules)) != 18 or "Caml_typedef" not in modules:
            raise ValueError(f"{target}: incomplete Caml_typedef environment or failed emission")
        if names is not None and modules != names:
            raise ValueError("different Caml_typedef imports")
        names = modules
        subset, _ = reference(src, str(focused), target)
        if not subset.get("emitted") or subset.get("modules") != names:
            raise ValueError(f"{target}: different dependencies or failed emission of the focused example")
    inputs = [src / root, *(src / "library" / (m.lower() + ".lem") for m in names if m != "Caml_typedef")]
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Indreln.Examples.Checkers")
    env = driver_environment(work)
    certify_scope(work, env, lines, rules)
    print(run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
              *compiled_standard(work), "--run", HERE / "IndrelnScope.lean",
              focused, *inputs, text=True, env=env).strip())


def schemes(work, remote):
    """Compare the kernel fixtures with both backends, including frontend refusals."""
    mod = "Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Tests"
    run("lake", "build", "--wfail", "+" + mod)
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    env = dict(os.environ, LEMLIB=str(src / "library"))
    # Read just the strings from the parsed fixtures, never a logical model.
    driver = work / "Sources.lean"
    driver.write_text(f"""module
import all {mod}
import Lean.Data.Json
open Silmaril.Logic.Lem {mod}
def text {{ss}} (_ : Shallow.Parsed ss) := ss.head!.2
#eval IO.println (Lean.toJson [text copy, text empty, text Rejections.direct, text Rejections.renamed,
  text Rejections.ctor, text Rejections.payload, text Rejections.every]).compress
""")
    copy, empty, direct, renamed, ctor, payload, every = json.loads(
        run("lake", "env", "lean", "-DwarningAsError=true", driver, text=True))
    for target, output, some in [("-hol", "probeScript.sml", "SOME"), ("-isa", "Probe.thy", "Some")]:
        def emit(text, *, error=None, warning=None):
            (work / "probe.lem").write_text(text + "\n")
            out = work / output
            out.unlink(missing_ok=True)
            p = subprocess.run([src / "bin/lem", target, "probe.lem"], cwd=work, env=env,
                               capture_output=True, text=True, timeout=120)
            if error:
                if p.returncode == 0 or error not in p.stderr:
                    raise ValueError(f"expected {target} to reject {error}: {p.stderr}")
                return ""
            p.check_returncode()
            if warning and warning not in p.stderr:
                raise ValueError(f"missing {target} warning: {warning}")
            return re.sub(r"\s+", "", out.read_text())

        def expect(data, *tokens):
            for token in tokens:
                if token not in data:
                    raise ValueError(f"missing {target} emission: {token}")

        expect(emit(copy), "solve", "[input]", "generic", "Copy")
        emit(direct, error="type mismatch")
        emit(renamed, error="type mismatch")
        # The two backends need Maybe.Just/Nothing to print a checker.
        prefix = "open import Maybe\n"
        wrapper = "\nval generic : forall 'a. tree -> maybe (list 'a)\nlet generic x = verify x"
        expect(emit(prefix + empty + wrapper), "Start_witness", "verify", some + "[]", "generic")
        emit(prefix + ctor, error="unbound variable")
        expect(emit(prefix + payload), "tree=Step_witness", "'a")
        expect(emit(prefix + every, warning="incomplete witness"), "Step_witness", "Reach")
        print(f"{target} polymorphic modes, checkers, rigid calls and incomplete-witness warning matched.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", help="local Lem repository containing the pin")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--scope", action="store_true", help="prepare Caml_typedef and check JdomEB on its datatype prefix")
    group.add_argument("--guarded", choices=("hol", "isabelle"),
                        help="check the 29 unchanged files with the guarded list adapter and all word widths")
    group.add_argument("--schemes", action="store_true", help="compare polymorphic relation auxiliaries")
    args = parser.parse_args()
    remote = str(Path(args.repository).resolve()) if args.repository else URL
    with tempfile.TemporaryDirectory() as directory:
        if args.scope:
            scope(Path(directory), remote)
        elif args.schemes:
            schemes(Path(directory), remote)
        elif args.guarded:
            guarded(Path(directory), remote, args.guarded)
        else:
            compare(Path(directory), remote)
