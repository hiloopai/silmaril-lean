module

import Silmaril.Logic.Smt.Exchange.Thms
import tests.cerberus.BmcGlobalScalarInit
meta import Silmaril.Logic.Smt.Exchange.Defs
meta import tests.cerberus.BmcGlobalScalarInit

open Silmaril.Logic.Smt
open Silmaril.Tests.Cerberus.BmcGlobalScalarInit (solverSample)

private def solve (solver : String) (root : System.FilePath) (tag : String) (s : Script) (values : Bool) :
    IO (List UInt8) := do
  let some input := Exchange.request s values | throw (IO.userError s!"cannot serialize {tag}")
  let path := root / (tag ++ ".smt2")
  IO.FS.writeBinFile path ⟨input.toArray⟩
  let out ← IO.Process.output { cmd := solver, args := #["--lang=smt2", "--tlimit=5000", path.toString] }
  IO.FS.writeFile (root / (tag ++ ".stdout")) out.stdout
  IO.FS.writeFile (root / (tag ++ ".stderr")) out.stderr
  unless out.exitCode == 0 do
    throw (IO.userError s!"cvc5 failed on {path} (exit {out.exitCode})")
  return out.stdout.toUTF8.data.toList

/-- Opt-in fixture runner; no solver is called by the default Lean regressions. -/
public def main : List String → IO Unit
  | [solver, outDir] => do
    let some sample := solverSample | throw (IO.userError "cannot compile the staged reader fixture")
    let root := System.FilePath.mk outDir
    IO.FS.createDirAll root
    let reply ← solve solver root "staged-global-sat" sample.script true
    let some checked := Exchange.decode sample.script reply |
      throw (IO.userError "SAT reply failed complete value acquisition or Script.Holds")
    unless sample.checkReport checked.model do
      throw (IO.userError "decoded model did not produce the expected read and generic execution view")
    IO.println s!"sat: revalidated {checked.values.length} declared values and {sample.script.asserts.length} assertions"
    IO.println "read=17 visible RF=[(21,22)]; exact generic view matched"
    if let .error e := sample.checkUpstream checked.model checked.holds then
      throw (IO.userError s!"pre-render upstream differential: {e}")
    IO.println "pre-render upstream graph matched under the checked event/thread renaming"
    unless (Exchange.decode sample.excludesLiteral reply).isNone do
      throw (IO.userError "original SAT reply was accepted after excluding global_read = 17")
    let no ← solve solver root "staged-global-excludes-literal" sample.excludesLiteral false
    unless Exchange.reportsUnsat no do
      throw (IO.userError "expected an UNSAT status after excluding the read literal")
    IO.println "global_read != 17: original SAT reply rejected; solver reported unsat (no proof checked)"
  | _ => throw (IO.userError "usage: CheckStagedGlobal /path/to/cvc5 OUTPUT_DIRECTORY")
