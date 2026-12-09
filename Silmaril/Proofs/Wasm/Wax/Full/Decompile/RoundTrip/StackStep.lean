module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Validation
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile

theorem singleI32Const_step_arity :
    (match Stack.moduleContext? RoundTrip.singleI32Const, RoundTrip.singleI32Const.funcs with
    | some C, [f] =>
        match f.body, Stack.funcState? C f with
        | [i], some s => (Stack.step s i).1 == ⟨0, 1⟩
        | _, _ => false
    | _, _ => false) = true := by
  decide

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
