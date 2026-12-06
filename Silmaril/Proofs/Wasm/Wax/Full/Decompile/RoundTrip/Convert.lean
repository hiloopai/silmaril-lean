module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.FoldTreeThms
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile

/- The production conversion equation for the actual folded forest.  The type list and
   forest come from the shipped singleton fixture and its public fold theorem.  These are
   the same `m.typeDefinitions` and depth `1` passed by `Convert.funcField`. -/
theorem singleI32Const_convert_forest :
    match Stack.foldModule? RoundTrip.singleI32Const with
    | some [body] =>
        Convert.forest RoundTrip.singleI32Const.typeDefinitions 1 body =
          .ok ([Convert.intLit .i32 (BitVec.ofNat 32 7)], [])
    | _ => False := by
  rw [Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldModule_tree] <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
