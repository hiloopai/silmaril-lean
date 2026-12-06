module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Binary.Core.Readback.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The symbolic parametric module passes the shipped production validator. -/
theorem constI32_valid (b : BitVec 32) : Validation.ModuleValid (constI32 b) := by
  rw [← Validation.validate?_isSome_iff]
  rfl

/-- Its sole function has the fixed empty locals list, independently of its literal. -/
theorem constI32_withinLocalsLimit (b : BitVec 32) :
    Binary.Core.WithinLocalsLimit (constI32 b) := by
  intro f hf
  simp [constI32] at hf
  subst f
  change 0 ≤ Decode.maxLocals
  decide

theorem constI32_input_ok (b : BitVec 32) :
    ∃ v, Input.ofModule (constI32 b) = .ok v :=
  Input.ofModule_ok_iff.mpr (constI32_valid b)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
