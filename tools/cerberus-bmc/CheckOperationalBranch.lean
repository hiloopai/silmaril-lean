module
import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Defs
import Silmaril.Cerberus.Codec.WellFormed.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Defs
meta import Silmaril.Cerberus.Codec.WellFormed.Defs
meta import Silmaril.Cerberus.Core.MemoryTrace.Defs

open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit
open Silmaril.Compiler.Core.Verified.GlobalReader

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
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  unless (TypedBranch.Initialized.prepare c runtime seed ∅ 0 20 21 22).isNone do
    throw (IO.userError "initializer accepted with zero fuel")
  unless (TypedBranch.Initialized.prepare c runtime seed ∅ 256 20 21 21).isNone do
    throw (IO.userError "initializer store and guard identifiers collided")
  let some p := TypedBranch.Initialized.prepare c runtime seed ∅ 256 20 21 22
    | throw (IO.userError "initialized branch preparation")
  let some _ := p.checkCanonical 4 | throw (IO.userError "canonical witness rejected")
  let .ok _ := Branch.Staged.compile p.shape 4 | throw (IO.userError "staged family did not compile")
  let id := p.slot.id
  let addr := p.slot.addr
  let v := p.old
  let start := p.erased.entry ∅ p.slot.memory id addr
  let out := run runtime ∅ 2048 start
  let events := Core.MemoryTrace.events out.actions
  let some (.defined (.loaded (.specified (.integer got)))) := out.ending
    | throw (IO.userError s!"operational outcome: {show String from match out.ending with
          | none => "fuel"
          | some (.error msg) | some (.unsupported msg) => msg
          | _ => "other"}; events {events}")
  let taken := v == c.reader.compare
  let expected := p.value
  let observed := observations runtime 2048 start
  unless got == expected && events == ["Load", "Store", "Load"] &&
      observed == ["Load", if taken then "guard true" else "guard false", "Store", "Load"] &&
      (Initializer.checkFootprint out.finalState.memory id addr expected).isSome do
    throw (IO.userError s!"operational result {got}; events {events}; expected {expected}")
  IO.println s!"initial={v}, comparison={c.reader.compare}, return={got}, observations={observed}, canonical witness accepted"

public def main (args : List String) : IO Unit := do
  let [capture, gz] := args | throw (IO.userError "usage: CheckOperationalBranch CAPTURE RUNTIME_CORE_SEXP_GZ")
  let input ← IO.FS.readFile capture
  let out ← IO.Process.output {cmd := "gzip", args := #["-dc", gz]}
  let .ok doc := Codec.WellFormed.parseDocument out.stdout | throw (IO.userError "runtime document")
  unless out.exitCode == 0 && doc.commit == TypedProfile.commit do throw (IO.userError "runtime pin")
  check input doc.file
  let [a, b, c] := input.splitOn "($iv 17)" | throw (IO.userError "value occurrence")
  check (a ++ "($iv 18)" ++ b ++ "($iv 17)" ++ c) doc.file
