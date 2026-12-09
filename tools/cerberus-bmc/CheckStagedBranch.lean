module

import Silmaril.Logic.Smt.Exchange.Defs
import tests.cerberus.BmcGlobalBranch
meta import Silmaril.Logic.Smt.Exchange.Defs
meta import tests.cerberus.BmcGlobalBranch

open Silmaril.Logic.Smt
open Silmaril.Tests.Cerberus.BmcGlobalBranch

private def runQuery (solver : String) (path : System.FilePath) (s : Script) (values : Bool) : IO String := do
  let some input := Exchange.request s values | throw (IO.userError "cannot serialize branch case")
  IO.FS.writeBinFile path ⟨input.toArray⟩
  let out ← IO.Process.output {cmd := solver, args := #["--lang=smt2", "--tlimit=5000", path.toString]}
  IO.FS.writeFile (path.toString ++ ".stdout") out.stdout
  IO.FS.writeFile (path.toString ++ ".stderr") out.stderr
  unless out.exitCode == 0 do throw (IO.userError s!"solver failed: {path}")
  return out.stdout

/-- External UNSAT is printed as status only. Every SAT result is checked in
Lean before comparison; this does not prove enumeration parity. -/
public def main : List String → IO Unit
  | [solver, directory] => do
    let some samples := solverCases | throw (IO.userError "branch staged family did not compile")
    let root := System.FilePath.mk directory
    IO.FS.createDirAll root
    let mut matched := false
    for (sample, i) in samples.zipIdx do
      let status ← runQuery solver (root / s!"branch_{i}.smt2") sample.script false
      if Exchange.reportsUnsat status.toUTF8.data.toList then
        IO.println s!"{sample.label}: solver reported unsat (no proof checked)"
      else
        unless status.trimAscii.toString == "sat" do throw (IO.userError s!"unexpected status for {sample.label}")
        let bytes ← runQuery solver (root / s!"branch_{i}_model.smt2") sample.script true
        let some reply := Exchange.decode sample.script bytes.toUTF8.data.toList
          | throw (IO.userError s!"model failed revalidation for {sample.label}")
        match sample.compare reply.model reply.holds with
        | .ok () =>
          matched := true
          IO.println s!"{sample.label}: upstream graph matched; revalidated {reply.values.length} values and {sample.script.asserts.length} assertions"
        | .error e => throw (IO.userError s!"{sample.label}: checked model differs from the upstream fixture: {e}")
    unless matched do throw (IO.userError "reference branch execution not matched")
  | _ => throw (IO.userError "usage: CheckStagedBranch /path/to/cvc5 OUTPUT_DIRECTORY")
