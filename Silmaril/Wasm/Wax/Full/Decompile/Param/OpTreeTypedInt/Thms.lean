module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedInt.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedInt

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Bridge a production `StoreInv` and shaped subtree allocation bounds to `TypedInt`. -/
theorem typedInt_of_storeInv
    (T : Typing) (t : Silmaril.Wasm.IntType) (base : Nat)
    (e : OpTree) (i : Instr Loc) (c : Nat)
    (hs : e.Shaped i) (hi : StoreInv T.store base ⟨Convert.numType (.int t), none⟩)
    (hbase : base ≤ c) (hsize : c + e.leaves ≤ T.store.nodes.size) :
    e.TypedInt T t i c :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedInt.typedInt_of_storeInv
    T t base e i c hs hi hbase hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param
