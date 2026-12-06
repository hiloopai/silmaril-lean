module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # Parameter and result cell setup for the generated function

This isolates the prefix of production `Elab.elabFuncWith` that binds the two generated
parameters and allocates the single `i32` result cell. It does not elaborate the body or run the
function finalization checks.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Convert

def generatedParams : List (Option Ident × ValType) :=
  [ (some (ident (localName 0)), .i32), (some (ident (localName 1)), .i32) ]

def generatedSetup : ElabM (Array Cell) := withScope do
  for (n, t) in generatedParams do
    if let some n := n then
      bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
  let rets ← [ValType.i32].mapM fun r => do
    fresh (.valtype (← resolveValType Loc.dummy r))
  modify fun s => { s with returns := rets.toArray }
  pure rets.toArray

/-- Production setup allocates parameter cells `0`, `1`, and result cell `2`. -/
theorem generatedSetup_stage :
    Elab.run {} generatedSetup =
      .ok (#[2], { nodes := #[.root (.valtype ⟨.i32, none⟩),
        .root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] }) := by
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower
