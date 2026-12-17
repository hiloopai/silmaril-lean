module

public import Silmaril.SSA.Refinement.RunUniformity.Escape.Defs
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Escape

/-!
# A single autonomous path when the Büchi test fails

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Sys.MarkBudget

variable {Z : Type*} {U : Sys Z} {s t : Z} {n k : ℕ} {path : ℕ → Z}

/-- A step-for-step simulation preserves the delay before the next move. -/
theorem Delay.sim {R : Z → Z → Prop} (sim : U.Sim U R) (rel : R s t)
    (h : Delay U n k s) : Delay U n k t :=
  Proofs.delay_sim sim rel h

/-- Every vertex on the escaping path still admits every finite demand. -/
theorem Escape.many (h : Escape U s path) (i : ℕ) : Many U (path i) :=
  Proofs.escape_many h i

/-- Every later vertex admits arbitrarily large demands at delays
that an earlier vertex cannot match. -/
theorem Escape.no_shortcut (h : Escape U s path) {i j : ℕ} (lt : i < j) (m : ℕ) :
    ∃ n ≥ m, ∃ k, Delay U n k (path j) ∧ ¬ Delay U n k (path i) :=
  Proofs.no_shortcut h lt m

/-- Extract a *single* path from unrelated finite witnesses. The
rank only controls unmarked observer moves. -/
theorem escape_of_failure (h : Many U s) (no : ¬ U.Inf s)
    (reps : ∀ t, U.Reach s t → FiniteReps U (U.step t) ∧ ∀ b, FiniteReps U (U.move t b))
    (rank : Z → ℕ) (step : ∀ v w, U.step v w → rank w ≤ rank v)
    (quiet : ∀ v w, U.move v false w → rank w < rank v) :
    ∃ path, Escape U s path :=
  Proofs.escape_of_failure h no reps rank step quiet

end SSA.Sys.MarkBudget
