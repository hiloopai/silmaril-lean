"""Reflect all source productions and replay untrusted ocamlyacc traces."""

import json
import os
import re
import tempfile


def extract(output):
    """Ignore LR states. Demand one numbered entry for every source production."""
    rows = []
    for line in output.splitlines():
        words = line.split()
        if not words or not words[0].isdigit():
            continue
        n = int(words[0])
        if n == 0:
            continue  # synthetic accept
        if n != len(rows) + 1:
            raise SystemExit(f"out-of-order production {n}")
        if n == 377 and words[1] == "%entry%":
            return rows
        if words[1] == "|" and rows:
            lhs, rhs = rows[-1][0], words[2:]
        elif words[2] == ":":
            lhs, rhs = words[1], words[3:]
        else:
            raise SystemExit(f"unrecognized production {line}")
        if not re.fullmatch("[a-z][a-z_0-9]*", lhs) or not all(
            re.fullmatch("[a-zA-Z][a-zA-Z_0-9]*", s) for s in rhs
        ):
            raise SystemExit(f"invalid grammar symbol in {line}")
        rows.append((lhs, rhs))
    raise SystemExit("missing synthetic entry rule")


def reflect(run, work):
    rows = extract((work / "grammar.output").read_text())
    data = ",\n  ".join(f'("{lhs}",{json.dumps(rhs)})' for lhs, rhs in rows)
    proof = work / "Numbered.lean"
    proof.write_text(f"""module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms
open Silmaril.Logic.Lem.Surface Parser.Certificate
set_option maxRecDepth 5000
def extracted : List Production := [
  {data}]

theorem agrees : grammar = extracted.toArray := rfl
example {{w f}} (h : check w f = true) : ∃ ts : Array Lexer.Token,
    Lexer.ScanSyntax {{file := f.filename}} .adjacent f.source.toList (.ok ts.toList) ∧
    Builds extracted.toArray ts ["file"] 0 [.decls f.decls] ts.size ∧
    Generates extracted.toArray ts ["file"] 0 ts.size := by
  rw [← agrees]
  obtain ⟨ts, hs, hb⟩ := check_exists_iff.mp ⟨w, h⟩
  exact ⟨ts, hs, hb, hb.generates⟩
""")
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", proof)
    print(f"File grammar: {len(rows)} kernel-checked numbered productions")


def traces(run, exe, paths):
    """Drop the synthetic shift and entry reduction around each parse."""
    with tempfile.TemporaryFile() as log:
        run(exe, "--sites", *paths, env=dict(os.environ, OCAMLRUNPARAM="p"), stderr=log)
        log.seek(0)
        steps = []
        for line in log:
            if b"shift to state " in line:
                steps.append(0)
            elif b"reduce by rule " in line:
                n = int(line.split()[-1])
                if n == 377:
                    if steps[:1] != [0] or steps[-1:] != [376]:
                        raise SystemExit("incomplete reference trace")
                    yield steps[1:]
                    steps = []
                else:
                    steps.append(n)
        if steps:
            raise SystemExit("unterminated reference trace")


def verify(run, work, here, exe, paths, reachable):
    reflect(run, work)
    hits = set()
    total = 0
    for path, steps in zip(paths, traces(run, exe, paths), strict=True):
        path.with_suffix(".lem.steps").write_text(" ".join(map(str, steps)))
        hits.update(steps)
        total += len(steps)
    if hits != reachable | {0}:
        raise SystemExit("wrong rule coverage in certified files")
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", here / "Certificates.lean", *paths)
    print(f"Located file certificates: {len(paths)} files, {total} steps, {len(reachable)} productions")


def kernel_files(run, work, src):
    """Recheck the original bytes, token array, selected tree and witness in Lean."""
    originals = ["tests/backends/coq_backend_skips.lem", "tests/backends/let_rec.lem",
                 "tests/backends/classes3.lem", "tests/backends/indreln2.lem", "library/pervasives.lem"]
    proof = work / "Certified.lean"
    text = """module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms
import all Silmaril.Logic.Lem.Shallow.Replay
open scoped Silmaril.Logic.Lem.Shallow
open Silmaril.Logic.Lem.Surface Parser.Certificate
set_option maxRecDepth 7000
set_option Elab.async false
"""
    for i, path in enumerate([src / p for p in originals] + [work / "sample-2.lem"]):
        source = json.dumps(path.read_bytes().decode("utf-8"), ensure_ascii=False)
        steps = list(map(int, path.with_suffix(".lem.steps").read_text().split()))
        text += f"""
namespace File{i}
lem_file original "{path.name}" => {source}
example : original.ast.source = include_str "{path.relative_to(work).as_posix()}" := rfl
def witness := (decode {steps}).getD .nil
theorem reconstructed : reconstruct original.tokens witness = some original.ast.decls := by lem_rfl
theorem checked : parse original.ast.filename original.ast.source witness = some original.ast :=
  parse_iff.mpr ⟨original.parse, check_iff.mpr
    ⟨_, Lexer.tokenize_iff.mp original.lex, reconstruct_iff.mp reconstructed⟩⟩
run_elab do
  for ax in ← Lean.collectAxioms ``checked do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
end File{i}
"""
    proof.write_text(text, encoding="utf-8")
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", proof)
    print(f"Kernel file certificates: {len(originals)} originals and a nested module")
