module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # Applicability of the factored function-elaboration equation

This names the exact function-elaboration call exposed by the constant-template second field
pass. It rewrites that production call through `elabFuncWith_eq_factored` without evaluating the
body or introducing a success premise.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Convert

def constElabFactored (b : BitVec 32) : ElabM (List TypedInstr) := withScope do
  let rets ← [ValType.i32].mapM fun r => do
    fresh (.valtype (← resolveValType Loc.dummy r))
  modify fun s => { s with returns := rets.toArray }
  elabFuncWithBody (constFieldCtx b).cfg [.i32] [intLit .i32 b] Loc.dummy none rets.toArray

/-- The exact `constEnv`/`constFieldCtx` call rewrites to the factored continuation. -/
theorem constElab_factored (b : BitVec 32) :
    Elab.run constEnv (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32]
      [intLit .i32 b] Loc.dummy none) =
      Elab.run constEnv (constElabFactored b) := by
  rw [elabFuncWith_eq_factored]
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower
