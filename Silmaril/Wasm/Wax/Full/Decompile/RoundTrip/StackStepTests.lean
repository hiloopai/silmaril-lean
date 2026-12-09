module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.StackStepThms

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests

open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile

example :
    (match Stack.moduleContext? singleI32Const, singleI32Const.funcs with
    | some C, [f] =>
        match f.body, Stack.funcState? C f with
        | [i], some s => (Stack.step s i).1 == ⟨0, 1⟩
        | _, _ => false
    | _, _ => false) = true := singleI32Const_step_arity

example : ∃ tss, Stack.foldModule? singleI32Const = some tss ∧
    tss.map Fold.flattenList = singleI32Const.funcs.map Wasm.Func.body :=
  singleI32Const_fold_shape

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Tests
