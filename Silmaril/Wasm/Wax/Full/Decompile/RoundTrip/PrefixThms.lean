module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip.Prefix

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full

theorem singleI32Const_valid : Validation.ModuleValid singleI32Const :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_valid

theorem singleI32Const_input_ok :
    ∃ v, Silmaril.Wasm.Wax.Full.Decompile.Input.ofModule singleI32Const = .ok v :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_input_ok

theorem singleI32Const_context_isSome :
    (Silmaril.Wasm.Wax.Full.Decompile.Stack.moduleContext? singleI32Const).isSome :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_context_isSome

theorem singleI32Const_fold_isSome :
    (Silmaril.Wasm.Wax.Full.Decompile.Stack.foldModule? singleI32Const).isSome :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_fold_isSome

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
