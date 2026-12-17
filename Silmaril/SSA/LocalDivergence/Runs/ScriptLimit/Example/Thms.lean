module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Example.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Example.Contrast
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Example.Finite
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Example.Continuation

/-!
# Residual children are essential even after a projected return

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit.Example

open Nom SepAlg Pool
open LockBudget (Config Stage Phase observer names run share system table scheduled)
open LockBudget.Child (Live Input invariant source target erase entry)
open scoped Pointwise ProdAlg

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

noncomputable section

/-- A single fork and a binary choice give two reachable entries
at exactly the same reservation, with all fields except the child
tree unchanged. Both keep that child live. -/
theorem contrast : ∃ D good bad, Contrast D good bad :=
  Proofs.contrast

/-- One source query with just one feedback line admits literal
replies landing in both pools. Even the scheduler names after
collection agree. No changes of spelling or of side steps occur. -/
theorem shared_query : ∃ w : Query launchSite (Input Unit), ∃ D good bad,
    w.rounds = 1 ∧ (∀ i, w.word.active i ↔ i < 1) ∧ w.offered source erase ∧
    Lands w D good ∧ Lands w D bad ∧ Contrast D good bad :=
  Proofs.shared_query

/-- Positive certificate, using a coherent stream for any batch
length. The child communicates through the existing lock. -/
theorem service_plan :
    Plan names (invariant ℕ) source target erase (fun _ => True) Service := by
  refine ⟨fun i => ⟨i, le_rfl, trivial⟩, ?_⟩
  rintro i v ⟨w, side, _, offer, read, marks⟩ _
  exact ⟨w, offer, fun _ => .inl ⟨side, read, marks⟩⟩

variable {D : Finset ℕ} {good bad : Config} {due : ℕ → Prop} {i : ℕ}
  {P : ℕ → Site observer (Input ℕ) → Prop}

theorem launch_entry : Entry names (invariant ℕ) target erase launchSite :=
  Proofs.launch_entry

variable {w : Query launchSite (Input Unit)}

/-- A literal reply can hand over to the service plan. The first
mark is due after the launch. -/
theorem Contrast.allows (h : Contrast D good bad) (yes : Lands w D good) :
    ∃ a : Reply w target erase, a.advances (invariant ℕ) (0 < ·) Service 0 :=
  Proofs.allows h yes

/-- Another reply to this one-line test cannot hand over to any
plan, even with arbitrary extra names, a different preimage of the
return and no marks due before the next cut. -/
theorem Contrast.blocks (h : Contrast D good bad) (no : Lands w D bad) (len : ∀ i, w.word.active i ↔ i < 1) :
    ∃ a : Reply w target erase, ∀ due P i, Plan names (invariant ℕ) source target erase due P →
      ¬ a.advances (invariant ℕ) due P i :=
  Proofs.blocks h no len

/-- Even arbitrarily long finite service on the same word cannot
fund a plan for the counting child. -/
theorem Contrast.no_plan (h : Contrast D good bad) (plan : Plan names (invariant ℕ) source target erase due P) :
    ¬ P i (site D bad) :=
  fun init => h.fails D (plan.infs LockBudget.Child.square h.badEntry init)

/-- No finite renewal predicate on the observer, projected input
and part can certify even the positive entry. It would certify the
negative one at exactly the same phase. -/
theorem Contrast.no_renewal (h : Contrast D good bad)
    {F : ℕ → Phase → Input Unit → Owned ℕ → Prop}
    (start : Site.observed F erase i (site D good)) :
    ¬ Renewal (E := observer) (invariant ℕ) names source erase due F :=
  fun r => h.no_plan (r.plan LockBudget.Child.square) start

end
end SSA.Designated.SC.Std.ScriptLimit.Example
