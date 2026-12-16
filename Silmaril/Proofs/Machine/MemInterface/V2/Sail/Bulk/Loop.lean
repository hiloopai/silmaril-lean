module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Defs

/-! Split off the last write and show that its source is still intact. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.Proofs

variable {α S : Type}

theorem empty (q : Input α) (d k : Nat) (h : Heap α) : paint q d k 0 h = h := by
  funext x
  unfold paint
  rw [ite_eq_right (by omega)]

private theorem lastRead (q : Input α) (d k n : Nat) (h : Heap α) :
    let back := q.backward d
    let i := if back then k else k+n
    q.get (paint q d (if back then k+1 else k) n h) i = q.get h i := by
  cases q with
  | constant _ => rfl
  | bytes s =>
    by_cases b : s < d <;> simp [Input.backward, Input.get, b, paint] <;> omega

private theorem lastWrite (q : Input α) (back : Bool) (d k n : Nat) (h : Heap α) :
    let i := if back then k else k+n
    put (paint q d (if back then k+1 else k) n h) (d+i) (q.get h i) =
      paint q d k (n+1) h := by
  funext x
  cases back <;> simp only [Bool.false_eq_true, ↓reduceIte, put, paint]
  all_goals grind

theorem walk_eq (q : Input α) (d k n : Nat) (h : Heap α) :
    walk (q.backward d) q d k n h = paint q d k n h := by
  induction n generalizing k with
  | zero => exact (empty q d k h).symm
  | succ n ih =>
    simp only [walk, ih]
    rw [lastRead, lastWrite]

/-- The step obligation is local. It sees the actual current heap, with
the next source and destination cells known to be intact. -/
theorem replay (q : Input α) (d k n : Nat) (h : Heap α) (embed : Heap α → S)
    (step : Nat → S → S → Prop)
    (one : ∀ i, k ≤ i → i < k+n → ∀ u, u (d+i) = h (d+i) → q.get u i = q.get h i →
      step i (embed u) (embed (put u (d+i) (q.get u i)))) :
    Chain step (q.backward d) k n (embed h) (embed (paint q d k n h)) := by
  induction n generalizing k with
  | zero => rw [empty]; rfl
  | succ n ih =>
    let j := if q.backward d then k+1 else k
    let i := if q.backward d then k else k+n
    let u := paint q d j n h
    refine ⟨embed u, ih j ?_, ?_⟩
    · intro l h₁ h₂
      unfold j at h₁ h₂
      split at h₁ <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> exact one l (by omega) (by omega)
    · have hr : q.get u i = q.get h i := lastRead q d k n h
      have hw : put u (d+i) (q.get u i) = paint q d k (n+1) h := by
        rw [hr]
        exact lastWrite q (q.backward d) d k n h
      have hd : u (d+i) = h (d+i) := by
        unfold u paint i j
        cases q.backward d <;> simp only [Bool.false_eq_true, ↓reduceIte]
        all_goals rw [ite_eq_right (by omega)]
      rw [← hw]
      exact one i (by unfold i; split <;> omega) (by unfold i; split <;> omega) u hd hr

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.Proofs
