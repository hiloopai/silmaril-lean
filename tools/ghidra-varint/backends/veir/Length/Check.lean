module

import Length.Emitted
import Veir.Input
import Veir.Panic

open Veir GhidraReplay.Length

/-- Keep the original VeIR context. The only evidence needed by
`Length.Thms` is the equality returned by this decision procedure. -/
private def identify (ctx : WfIRContext OpCode) (fn : OperationPtr) :
    Except String (PLift (inspect ctx.raw fn = emitted)) :=
  if shape : inspect ctx.raw fn = emitted then .ok ⟨shape⟩
  else .error "Length CFG mismatch after VeIR verification"

public def main (args : List String) : IO Unit := do
  enableExitOnPanic
  let [mlir] := args | throw (IO.userError "expected length.mlir")
  let (ctx, fn, _) ← IO.ofExcept (← Input.parseSourceFile (some mlir)
    (allowUnregisteredDialect := false) (verifyAfterParse := true))
  let _ ← IO.ofExcept (identify ctx fn)
  let size := (pcs.map (fun pc => (packet pc).rows.length)).sum
  IO.println s!"Verified VeIR context matches the reified image ({pcs.length} blocks, {size} operations)"
