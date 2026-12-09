module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Validation
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile

theorem singleI32Const_valid : Validation.ModuleValid RoundTrip.singleI32Const := by
  decide

theorem singleI32Const_input_ok :
    ∃ v, Input.ofModule RoundTrip.singleI32Const = .ok v := by
  exact Input.ofModule_ok_iff.mpr singleI32Const_valid

theorem singleI32Const_context_isSome :
    (Stack.moduleContext? RoundTrip.singleI32Const).isSome := by
  decide

theorem singleI32Const_fold_isSome :
    (Stack.foldModule? RoundTrip.singleI32Const).isSome := by
  exact Stack.foldModule_isSome (validate?_isSome_iff.mpr singleI32Const_valid)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
