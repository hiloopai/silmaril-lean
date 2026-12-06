module
import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Defs
import Silmaril.Compiler.Core.Verified.ConvInt.Defs
import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Defs
import Silmaril.Cerberus.Codec.WellFormed.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Defs
meta import Silmaril.Compiler.Core.Verified.ConvInt.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Defs
meta import Silmaril.Cerberus.Codec.WellFormed.Defs
meta import Silmaril.Cerberus.Core.MemoryTrace.Defs

open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit
open Silmaril.Compiler.Core.Verified.GlobalReader
open Silmaril.Compile.Core.Verified.ConvInt

private def observations (file : Program) : Nat → State → List String
  | 0, _ => []
  | fuel+1, before =>
    match step file ∅ before with
    | .ended .. => []
    | .step tr =>
      let noticed := match before.control, before.stack, tr.action with
        | .value .true, .effectIf .. :: _, .tau => ["guard true"]
        | .value .false, .effectIf .. :: _, .tau => ["guard false"]
        | _, _, .memory name => [name]
        | _, _, _ => []
      noticed ++ observations file fuel tr.after

private def check (input : String) (runtime : Program) : IO Unit := do
  let some c := TypedBranch.decode input | throw (IO.userError "selection")
  unless isConvInt runtime c.reader.integerConverter && isConvLoadedIntUsing runtime c.projection.converter c.reader.integerConverter do
    throw (IO.userError "runtime conversion checks")
  let some init := Initializer.erase c.projection.global.shape.body | throw (IO.userError "initializer erasure")
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  let initRun := run runtime ∅ 256 (Initializer.start init ∅ seed)
  let some (.defined (.object (.pointer (.allocated id addr)))) := initRun.ending
    | throw (IO.userError "initializer did not produce pointer")
  let v := c.projection.global.shape.literal
  unless Initializer.memoryEvents initRun.actions == ["Create", "Store"] &&
      (Initializer.checkFootprint initRun.finalState.memory id addr v).isSome do
    throw (IO.userError "initializer memory")
  let some body := c.erase | throw (IO.userError "reader erasure")
  let some guard := TypedBranch.Guard.selectPrefix body | throw (IO.userError "guard prefix rejected")
  unless (TypedBranch.Guard.selectArm guard true).isSome && (TypedBranch.Guard.selectArm guard false).isSome do
    throw (IO.userError "selected store spines rejected")
  let some _ := TypedBranch.Guard.selectReturn guard | throw (IO.userError "final load/return spine rejected")
  let start := body.entry ∅ initRun.finalState.memory id addr
  let out := run runtime ∅ 2048 start
  let events := Core.MemoryTrace.events out.actions
  let some (.defined (.loaded (.specified (.integer got)))) := out.ending
    | throw (IO.userError s!"operational outcome: {show String from match out.ending with
          | none => "fuel"
          | some (.error msg) | some (.unsupported msg) => msg
          | _ => "other"}; events {events}")
  let taken := v == guard.load.literal
  let expected := if taken then c.reader.yes.literal else c.reader.no.literal
  let observed := observations runtime 2048 start
  unless got == expected && events == ["Load", "Store", "Load"] &&
      observed == ["Load", if taken then "guard true" else "guard false", "Store", "Load"] &&
      (Initializer.checkFootprint out.finalState.memory id addr expected).isSome do
    throw (IO.userError s!"operational result {got}; events {events}; expected {expected}")
  IO.println s!"initial={v}, comparison={c.reader.compare}, return={got}, observations={observed}"

public def main (args : List String) : IO Unit := do
  let [capture, gz] := args | throw (IO.userError "usage: CheckOperationalBranch CAPTURE RUNTIME_CORE_SEXP_GZ")
  let input ← IO.FS.readFile capture
  let out ← IO.Process.output {cmd := "gzip", args := #["-dc", gz]}
  let .ok doc := Codec.WellFormed.parseDocument out.stdout | throw (IO.userError "runtime document")
  unless out.exitCode == 0 && doc.commit == TypedProfile.commit do throw (IO.userError "runtime pin")
  check input doc.file
  let [a, b, c] := input.splitOn "($iv 17)" | throw (IO.userError "value occurrence")
  check (a ++ "($iv 18)" ++ b ++ "($iv 17)" ++ c) doc.file
