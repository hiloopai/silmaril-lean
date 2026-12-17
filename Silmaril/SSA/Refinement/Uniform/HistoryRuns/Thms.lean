module

public import Silmaril.SSA.Refinement.Uniform.HistoryRuns.Defs

import Silmaril.Proofs.SSA.Refinement.Uniform.HistoryRuns.Rules
import Silmaril.Proofs.SSA.Refinement.Uniform.HistoryRuns.Frame

/-!
# Unrestricted uniformity fails on a progressing SC history model

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`,
“`Unif` at the pool” at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
These independent results apply his interfaces to the existing history
example. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/history-uniformity.md`.
-/

public section

namespace SSA.Refinement.Uniform.HistoryRuns
open Nom Pool SepAlg Designated.SC Designated.Ref
open scoped ProdAlg PoolTraces.Uniformity
open Labels (roundL roundR feedbackL feedbackR M K)

/-- The projected round equation at every admitted input with safety triples. -/
theorem square_safe : CEqLab stageOne (.prod K K) roundL roundR M :=
  Proofs.square_safe

/-- The projected round equation with validity on runs. -/
theorem square_runs : SC.CEqLabRuns onRuns (.prod K K) roundL roundR M :=
  Proofs.square_runs

/-- The feedback equation with safety triples fails at a fitting entry. -/
theorem not_feedback_safe : ¬ CEqLab stageOne K feedbackL feedbackR M :=
  Proofs.not_feedback_safe

/-- The feedback equation with validity on runs fails at the same entry. -/
theorem not_feedback_runs : ¬ SC.CEqLabRuns onRuns K feedbackL feedbackR M :=
  Proofs.not_feedback_runs

variable {P : ∀ {X Z : Type} [Nominal ℤ X] [Nominal ℤ Z], Finset ℤ → Set (X × Share) → (X → Z) → Prop}

/-- Any guard admitting the counter invariant and erasure at empty support is insufficient for (S). -/
theorem not_unifOn_stageOne (allow : P ∅ (entries ℤ) erase) : ¬ stageOne.UnifOn P :=
  Proofs.not_unifOn_stageOne allow

/-- The same single admitted map refutes the law with (R) and the start guard. -/
theorem not_unifOn (allow : P ∅ (entries ℤ) erase) : ¬ onRuns.UnifOn P :=
  Proofs.not_unifOn allow

/-- Stage one of the SC order on runs fails unrestricted uniformity on this model. -/
theorem not_unif_stageOne : ¬ stageOne.Unif :=
  not_unifOn_stageOne (P := fun _ _ _ => True) trivial

/-- Negative instance of the all-model claim for `EqSemRuns.pool`.
The instance has W1, equivariance, no invention, locality, precision and progress. -/
theorem not_unif : ¬ onRuns.Unif :=
  not_unifOn (P := fun _ _ _ => True) trivial

/-- Even a constant map forgetting at most one name at each entry can fail. -/
theorem not_unif_one_name :
    ¬ onRuns.UnifOn (fun sc J τ => (Set.range τ).Subsingleton ∧
      ∀ x p, (x, p) ∈ J → (supp x \ (sc ∪ supp (τ x) ∪ supp p)).card ≤ 1) :=
  Proofs.not_unif_one_name

/-- The writer can issue a ticket linking to a name supplied by the instruction. -/
theorem link_outcome {a b : ℤ} (ne : b ≠ a) (i : ℕ) :
    Res.mk {b} (b, writer (i + 1) (FMap.single b ⟨(i, .inr a)⟩)) ∈ outcomes (.inr a) (writer i) :=
  Proofs.link_outcome ne i

/-- At reader prefix 1 any link fits. At prefix 2 its contents must be the actual
predecessor key. Replacing just that name by any other breaks compatibility. -/
theorem link_fits {a b : ℤ} (ne : b ≠ a) (prev next : ℤ) (checkBoth : Bool) :
    (∃ w, Join (ticket b (1, .inr next)) (linkFrame a prev checkBoth) w) ↔
      (checkBoth = true → next = a) :=
  Proofs.link_fits ne prev next checkBoth

/-- Even after identifying fresh representatives, a keyless allocation has infinitely many outcomes. -/
theorem infinite_choices (i : ℕ) : (outcomes (.inl ()) (writer i)).Infinite :=
  Proofs.infinite_choices i

end SSA.Refinement.Uniform.HistoryRuns
