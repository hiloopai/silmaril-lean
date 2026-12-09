module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile

example : Validation.ModuleValid singleI32Const := singleI32Const_valid
example : ∃ v, Input.ofModule singleI32Const = .ok v := singleI32Const_input_ok
example : (Stack.moduleContext? singleI32Const).isSome :=
  singleI32Const_context_isSome
example : (Stack.foldModule? singleI32Const).isSome := singleI32Const_fold_isSome

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests
