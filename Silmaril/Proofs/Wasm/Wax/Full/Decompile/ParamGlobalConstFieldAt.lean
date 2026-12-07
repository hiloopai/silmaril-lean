module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem instrItems_int (s : String) (l : Loc) :
    Conditions.instrItems (.mk (.int s) l {}) = [] :=
  Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
    (by simp [Conditions.instrChildren])

theorem instrItems_intLitAt (b : BitVec 32) (lo lop li : Loc) :
    Conditions.instrItems (intLitAt b lo lop li) = [] := by
  unfold intLitAt
  split
  · exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren, instrItems_int])
  · exact instrItems_int _ _

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt
