module

public import Silmaril.SSA.LoopConversion.Backup.Defs
public import Silmaril.SSA.LoopConversion.Reset.Thms
public import Silmaril.SSA.LoopConversion.Backup.Rule

import Silmaril.Proofs.SSA.LoopConversion.Overwrite

/-! Simulation for arbitrary threaded rounds and a many-to-one overwrite. -/

public section
namespace SSA.Designated.SC.Std.PrivateStore
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

/-- The original store terminates on every owned numeric cell. -/
theorem numeric_total (j : ℕ) : CValidLabT (holds (A := A) j) (put j) numeric :=
  OverwriteProofs.numeric_total j

/-- Its nominal outcome, including the heap, is unique. -/
theorem numeric_single (j : ℕ) : Labels.Single (numeric (A := A)) (put j) :=
  OverwriteProofs.numeric_single j

/-- The auxiliary store remembers the erased value in its result. -/
theorem stash_valid (j : ℕ) : CValidLab (saved (A := A) j) (stash j) numeric :=
  OverwriteProofs.stash_valid j

/-- Restoring the saved number re-establishes the original input type. -/
theorem restore_valid (j : ℕ) : CValidLab (numeric (A := A)) restore (saved j) :=
  OverwriteProofs.restore_valid j

/-- Stashing and restoring is identity at the original type. -/
theorem stash_restore (j : ℕ) : CEqLab (PoolOrders.SC.Std.poolEq A) numeric
    ((stash j).ssubst restore) .stoup numeric :=
  OverwriteProofs.stash_restore j

/-- Forgetting the saved value is pure. -/
theorem drop_pure : (dropValue (A := A)).Pure :=
  OverwriteProofs.drop_pure (A := A)

/-- An erased number has no names. The address occurs in the owned heap. -/
theorem drop_names (j : ℕ) : (dropValue (A := A)).KeepsNames (saved j) :=
  OverwriteProofs.drop_names j

/-- Restoring and then doing the original store just forgets the backup. -/
theorem restore_put (j : ℕ) :
    CEqLab (PoolOrders.SC.Std.poolEq A) (holds j) (restore.ssubst (put j)) dropValue (saved j) :=
  OverwriteProofs.restore_put j

/-- No valid label, even a threaded one, can undo the store on every numeric
input. Without the backup the proposed inverse would equal two distinct stores. -/
theorem no_inverse (j : ℕ) (p : Label (A := A) loc loc) (vp : CValidLab numeric p (holds j)) :
    ¬ CEqLab (PoolOrders.SC.Std.poolEq A) numeric ((put j).ssubst p) .stoup numeric :=
  OverwriteProofs.no_inverse j p vp

variable {l k : sigD16.LTy} {L : LTyR (thr A).parts [] l} {K : LTyR (thr A).parts [] k}
  {e : Label (A := A) l k} {t u : Label (A := A) (.prod k loc) loc}

/-- On the standard heap, the one-round square suffices for a store of
a fixed number over any owned number. The loop bodies need only partial
validity. The result includes all five tests of the SC order on runs. -/
theorem overwrite (j : ℕ) (ve : CValidLab L e K)
    (vt : CValidLab (.prod K numeric) t numeric) (vu : CValidLab (.prod K (holds j)) u (holds j))
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K numeric (holds j) t u (put j)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) ((put j).ssubst (.fix e u)) numeric :=
  Labels.with_backup equivariantD16 Heap.w1
    (PoolOrders.SC.EqSem.pool_unifN (thr A) equivariantD16 noInventD16 Heap.w1 localActD16)
    ve vt vu (numeric_total j).forget (stash_valid j) (restore_valid j)
    (stash_restore j) (restore_put j) drop_pure (drop_names j) sq

end
end SSA.Designated.SC.Std.PrivateStore
