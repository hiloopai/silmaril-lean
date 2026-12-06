module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.StackStepThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile

example : singleI32Const_step_arity_check = true := singleI32Const_step_arity

example : ∃ tss, Stack.foldModule? singleI32Const = some tss ∧
    tss.map Fold.flattenList = singleI32Const.funcs.map Wasm.Func.body :=
  singleI32Const_fold_shape

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests
