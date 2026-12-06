module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Fold

def singleI32Const_foldTree : Fold.Term :=
  .node (.intConst .i32 (BitVec.ofNat 32 7)) 0 [] []

theorem singleI32Const_foldFunc_tree :
    (match Stack.moduleContext? RoundTrip.singleI32Const, RoundTrip.singleI32Const.funcs with
    | some C, [f] => Stack.foldFunc? C f = some [singleI32Const_foldTree]
    | _, _ => False) := by
  decide

theorem singleI32Const_foldModule_tree :
    Stack.foldModule? RoundTrip.singleI32Const = some [[singleI32Const_foldTree]] := by
  decide

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
