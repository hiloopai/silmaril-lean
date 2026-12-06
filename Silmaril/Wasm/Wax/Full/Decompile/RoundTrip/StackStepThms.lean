module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip.StackStep

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Fold

def singleI32Const_step_arity_check : Bool :=
  match Stack.moduleContext? singleI32Const, singleI32Const.funcs with
  | some C, [f] =>
      match Stack.funcState? C f with
      | some s => (Stack.step s (.intConst .i32 (BitVec.ofNat 32 7))).1 == ⟨0, 1⟩
      | none => false
  | _, _ => false

theorem singleI32Const_step_arity : singleI32Const_step_arity_check = true :=
  by
    simpa [singleI32Const_step_arity_check] using
      (Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_step_arity)

theorem singleI32Const_fold_shape :
    ∃ tss, Stack.foldModule? singleI32Const = some tss ∧
      tss.map Fold.flattenList = singleI32Const.funcs.map Wasm.Func.body :=
  Stack.foldModule_of_valid singleI32Const_valid

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
