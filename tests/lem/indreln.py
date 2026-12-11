#!/usr/bin/env python3
"""Compare scheduled modes against the pinned Lem backends and generated OCaml."""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check import HERE, URL, fetch, run
from coverage import driver_environment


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

    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Linked",
        "+Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests", "+Silmaril.Logic.Lem.Standard.Thms")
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


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B tests/lem/indreln.py [local Lem repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory), remote)
