module

import Silmaril.Dwarf.Frame.Defs
meta import Silmaril.Dwarf.Frame.Defs

/-! # Check a fresh x86-64 compiler fixture using independently observed caller values -/

open Silmaril.Dwarf.Frame

public def main (args : List String) : IO Unit := do
  let [sectionFile, sampleFile] := args | throw (IO.userError "expected section and sample paths")
  let lines ← IO.FS.lines sampleFile
  let words ← lines.toList.mapM fun line => do
    let some v := line.toNat? | throw (IO.userError "expected an unsigned word")
    pure v
  let [cfa, callerFp, ret, pc, sp, fp, savedFp, savedRet] := words
    | throw (IO.userError "incomplete execution sample")
  let m : Machine := {
    width := .w64
    reg := fun r => if r = 6 then some fp else if r = 7 then some sp else none
    load := fun a => if a = fp then some savedFp else if a = fp + 8 then some savedRet else none }
  let snap : Snapshot := ⟨cfa, ret, [(6, callerFp)]⟩
  let bytes ← IO.FS.readBinFile sectionFile
  let s ← match decodeFrame .little bytes (some .w64) with
    | .error err => throw (IO.userError (reprStr err))
    | .ok s => pure s
  let eval := scalarEvaluator .little
  if let .error err := s.validateAt pc m snap eval then
    throw (IO.userError (reprStr err))
  let .error (.recovery (.columnMismatch 16 _ _)) :=
    s.validateAt pc m { snap with returnAddress := ret + 1 } eval
    | throw (IO.userError "expected return address mismatch")
  let .error (.recovery (.missingWord _)) :=
    s.validateAt pc { m with load := fun _ => none } snap eval
    | throw (IO.userError "expected missing word evidence")
