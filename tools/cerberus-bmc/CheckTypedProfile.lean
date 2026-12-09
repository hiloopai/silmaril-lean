module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs
import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Thms
import Silmaril.Cerberus.Codec.WellFormed.Defs
import Silmaril.Logic.Smt.Exchange.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Defs
meta import Silmaril.Cerberus.Codec.WellFormed.Defs
meta import Silmaril.Logic.Smt.Exchange.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1.Defs

open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit
open Silmaril.Compiler.Core.Verified.GlobalReader
open Silmaril.Logic.Smt

private def checkModel (solver output : String) (script : Script) (expected : Int) :
    IO (Exchange.CheckedModel script) := do
  let some request := Exchange.request script true | throw (IO.userError "cannot emit staged typed profile")
  let path := System.FilePath.mk output
  IO.FS.writeBinFile path ⟨request.toArray⟩
  let result ← IO.Process.output { cmd := solver, args := #["--lang=smt2", "--tlimit=5000", output] }
  IO.FS.writeFile (output ++ ".stdout") result.stdout
  IO.FS.writeFile (output ++ ".stderr") result.stderr
  unless result.exitCode == 0 do throw (IO.userError "solver failed")
  let some reply := Exchange.decode script result.stdout.toUTF8.data.toList
    | throw (IO.userError "solver response failed Lean revalidation")
  let z := Silmaril.Cerberus.Bmc.WitnessSmt.readInt reply.model BodyRead.Smt.readName
  unless z == expected do throw (IO.userError "staged model and concrete return differ")
  IO.println s!"staged read {z}; revalidated {reply.values.length} values and {script.asserts.length} assertions"
  return reply

private def check (capture runtime : String) (solver : Option (String × String))
    (execution : Option String := none) : IO Unit := do
  let input ← IO.FS.readFile capture
  let some typed := TypedProfile.decode input | throw (IO.userError "typed profile rejected")
  let out ← IO.Process.output { cmd := "gzip", args := #["-dc", runtime] }
  unless out.exitCode == 0 do throw (IO.userError "cannot decompress runtime capture")
  let .ok doc := Codec.WellFormed.parseDocument out.stdout | throw (IO.userError "runtime document rejected")
  unless doc.commit == TypedProfile.commit do throw (IO.userError "runtime pin differs")
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  let some p := Allocate.prepare typed.file typed.converter typed.reader doc.file seed ∅ 20 21 22
    | throw (IO.userError "real typed capture failed allocation-derived preparation")
  let some init := Initializer.execute p 10000 | throw (IO.userError "typed initializer trace rejected")
  let some g := BodyRead.Smt.profile p.reader.inner 4 | throw (IO.userError "same-location profile rejected")
  let .ok c := BodyRead.Smt.Staged.compile g | throw (IO.userError "staged profile rejected")
  let reader := p.reader.shape
  unless reader.returnLocations {reader.loadMemory init.memory with lastUsed := some p.id} do
    throw (IO.userError "reader's post-load diagnostic location condition failed")
  let result := run doc.file ∅ 10000 (reader.entryState (BodyRead.entryEnv p.reader.inner.global ∅) [] init.memory)
  unless Initializer.memoryEvents result.actions == ["Load"] do throw (IO.userError "unexpected reader actions")
  let some (.defined (.loaded (.specified (.integer z)))) := result.ending
    | throw (IO.userError "reader did not return a specified integer")
  unless z == p.source.shape.literal && p.id == 6 && p.addr == 104 do
    throw (IO.userError "literal or local allocation mismatch")
  IO.println s!"typed global ID {typed.global.name.number}; reader ID {typed.reader.number}; local allocation ({p.id}, {p.addr})"
  IO.println s!"Core Create; Store; Load; returned specified({z})"
  if let some (binary, path) := solver then
    let reply ← checkModel binary path (BodyRead.Smt.Staged.script g c) z
    if let some path := execution then
      let up ← IO.FS.readFile path
      let result := do
        let graph ← BodyRead.Smt.Staged.ExecutionV1.decode up
        BodyRead.Smt.Staged.ExecutionV1.compareGraph g c reply.model reply.holds graph
          ⟨[(0,20), (1,21), (2,22)], [(0,4)]⟩ z
      if let .error e := result then throw (IO.userError e)
      IO.println "pre-render upstream graph matched under the checked event/thread renaming"

/-- Opt-in replay of the exported snapshot and separately checked runtime
capture. No solver is needed unless explicitly provided. -/
public def main : List String → IO Unit
  | [capture, runtime] => check capture runtime none
  | [capture, runtime, solver, output] => check capture runtime (some (solver, output))
  | [capture, runtime, solver, output, witness] => check capture runtime (some (solver, output)) (some witness)
  | _ => throw (IO.userError "usage: CheckTypedProfile CAPTURE RUNTIME_CORE_SEXP_GZ [CVC5 REQUEST_FILE [EXECUTION_JSONL]]")
