module

public import Silmaril.SSA.ConcurrentAudit.Observations.Defs
import Silmaril.Proofs.SSA.ConcurrentAudit.Observations

/-! New proofs for the observation tests in Neel Krishnaswami's *ssa-v2*,
concurrent model §5.8. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Observations

open Nom Seg

/-- Repeating the one end gives stationary divergence exactly for a motionless round. -/
theorem feedback_dead (m : Mark) :
    () ∈ (Obs.dagger (fun _ _ => True) (feedback m) ()).dead ↔ m.moved = false :=
  Proofs.feedback_dead m

/-- The same feedback has infinite marked interaction exactly for a marked round. -/
theorem feedback_inf (m : Mark) :
    (Obs.dagger (fun _ _ => True) (feedback m) ()).inf ↔ m.marked = true :=
  Proofs.feedback_inf m

/-- No choice of the initial name is observable. -/
theorem hidden_eq {L : Type} (a b : ℕ) : hidden (L := L) a = hidden b :=
  Proofs.hidden_eq a b

/-- Every permutation preserves the set of guesses. -/
theorem guess_equivariant (π : FinPerm ℕ) (m : Mark) (o : Res ℕ ℕ) :
    (m, o) ∈ (guess ()).ex → (m, π • o) ∈ (guess ()).ex :=
  Proofs.guess_equivariant π m o

/-- Even with empty support for the set, no finite bound covers its members. -/
theorem guess_unbounded (D : Finset ℕ) :
    ∃ o, (1, o) ∈ (guess ()).ex ∧ ¬ supp o ⊆ D :=
  Proofs.guess_unbounded D

/-- The right bracketing can hide a guessed name. The left has only free names.
There are no dead labels. -/
theorem guess_not_assoc (a : ℕ) :
    rawBind ∅ (rawBind ∅ (hidden a) forget) guess ≠
      rawBind ∅ (hidden a) (fun b => rawBind ∅ (forget b) guess) :=
  Proofs.guess_not_assoc a

/-- The left bracketing reports the parameter as a covered name. The right
cannot. Neither continuation guesses a free name. -/
theorem literal_not_assoc (a : ℕ) :
    rawBind {a} (rawBind ∅ (hidden a) report) (give a) ≠
      rawBind {a} (hidden a) (fun b => rawBind {a} (report b) (give a)) :=
  Proofs.literal_not_assoc a

end SSA.ConcurrentAudit.Observations
