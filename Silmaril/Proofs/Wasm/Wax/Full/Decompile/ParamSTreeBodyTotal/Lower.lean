module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeTypedLower.Thms
import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Production lowering of a typed `STree` emits `stTcode` and preserves the state at any depth. -/
private theorem lowerWith_sTree_total (L : GC.LEnv) (T : Typing) {e : STree} {ti : TypedInstr}
    (hty : STree.LowTyped T e ti) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ((lowerWith (lanesWith L) ti).run T).run st = .ok (stTcode e, st) := by
  rw [← Lower.Total.lowerAt_lanesWith L (e.depth + 2) ti]
  exact lowerAt_sTree L T hty (e.depth + 2) (Nat.le_refl _) st hloc

/-- The singleton typed body lowers from the production `i32` entry state at any depth. -/
theorem mapM_lowerWith_sTree_entry_total (L : GC.LEnv) (T : Typing) {e : STree} {ti : TypedInstr}
    (hty : STree.LowTyped T e ti) :
    (([ti].mapM (lowerWith (lanesWith L))).run T).run
        (Fragment.lowerEntry none (treeSign .i32).params) =
      .ok ([stTcode e], Fragment.lowerEntry none (treeSign .i32).params) := by
  have h := lowerWith_sTree_total L T hty _ (lowerEntry_treeSign_lookup .i32)
  simp only [ReaderT.run, StateT.run] at h
  simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, h, pure, ReaderT.pure, StateT.pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeBodyTotal
