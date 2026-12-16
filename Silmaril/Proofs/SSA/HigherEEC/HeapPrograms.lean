module

public import Silmaril.SSA.HigherEEC.HeapPrograms

/-! # Restricted outcomes of repeated writes -/

public section

namespace Silmaril.Proofs.SSA.HigherEEC.HeapPrograms

open _root_.SSA (Val)
open Silmaril.SSA.HeapSlice (pts)
open Silmaril.SSA.HeapLocal Silmaril.SSA.HigherEEC.Structural

variable (A : Type) [DecidableEq A] [Infinite A] (u : ℕ → ℕ)

theorem writes (a : A) (m n : ℕ) :
    (loop (pts A) (countdown (pts A) (Cell.update A u)) n (a, .num m)).run =
      Out.ok ∅ (slot (pts A) PUnit.unit (a, .num ((u^[n]) m))) := by
  induction n generalizing m with
  | zero => rw [countdown_zero]; rfl
  | succ n ih =>
    rw [countdown_succ]
    let g := loop (pts A) (countdown (pts A) (Cell.update A u)) n
    change (extend g (Cell.update A u (a, .num m))).run = _
    rw [extend_ok _ (Cell.update_run A u a (.num m)), Out.hide_empty]
    exact ih (u m)

end Silmaril.Proofs.SSA.HigherEEC.HeapPrograms
