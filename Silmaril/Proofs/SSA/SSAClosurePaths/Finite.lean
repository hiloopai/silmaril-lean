module

public import Silmaril.SSA.SSAClosurePaths.Finite.Defs
public import Silmaril.Proofs.SSA.SSAClosurePaths.Guard

/-! Read a finite response history against the actual instructions. -/

public section

namespace SSA.Closure.Paths.Proofs

open Process

variable {M : Schema} {I : Runtime M} {A Z : Type} (g : Machine I A Z)

private noncomputable def walk (p : Plan I (Z ⊕ A)) : Process I Z :=
  p.run (Sum.elim ret (loop g.openRun))

private theorem walk_branch (b : A) : walk g (.done (.inr b)) = (walk g (g b)).tick :=
  g.loop_eq b

private theorem visit_sound {p w z} (h : g.Visit p w z) : z ≠ .invalid ∧ walk g p w = z := by
  induction h with
  | ret | silent | query => exact ⟨by simp, rfl⟩
  | branch => rw [walk_branch]; exact ⟨by simp, rfl⟩
  | transfer _ ih => rw [walk_branch]; exact ih
  | tick _ ih => exact ih
  | answer y _ ih => simpa only [walk, Plan.run, ask, dite_true] using ih

private theorem visit_complete (w : Word I) (p : Plan I (Z ⊕ A))
    {z : Head I Z} (valid : z ≠ .invalid) (h : walk g p w = z) : g.Visit p w z := by
  induction w generalizing p with
  | nil =>
    subst z
    cases p with
    | done r =>
      cases r with
      | inl v => exact .ret v
      | inr b => rw [walk_branch]; exact .branch b
    | tick p => exact .silent p
    | ask q k => exact .query q k
  | cons a w ih =>
    cases p with
    | done r =>
      cases r with
      | inl v => exact (valid h.symm).elim
      | inr b =>
        rw [walk_branch] at h
        cases a with
        | none => exact .transfer (ih _ h)
        | some _ => exact (valid h.symm).elim
    | tick p =>
      cases a with
      | none => exact .tick (ih _ h)
      | some _ => exact (valid h.symm).elim
    | ask q k =>
      cases a with
      | none => exact (valid h.symm).elim
      | some e =>
        obtain ⟨q', y⟩ := e
        by_cases eq : q' = q
        · subst q'
          simp only [walk, Plan.run, ask, dite_true] at h
          exact .answer y (ih _ h)
        · simp only [walk, Plan.run, ask, eq, dite_false] at h
          exact (valid h.symm).elim

theorem reaches_iff (a : A) (w : Word I) (z : Head I Z) :
    g.Reaches a w z ↔ z ≠ .invalid ∧ g.run a w = z :=
  ⟨visit_sound g, fun h => visit_complete g w (g a) h.1 h.2⟩

end SSA.Closure.Paths.Proofs
