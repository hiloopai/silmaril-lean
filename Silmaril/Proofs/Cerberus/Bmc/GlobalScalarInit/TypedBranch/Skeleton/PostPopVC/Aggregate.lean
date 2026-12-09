module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate

theorem tracked_eq (c : Capture) (v : Valuation) (ok : check c = true) (laws : Laws c v) :
    tracked c v = (v c.tracker && (restored c v && !(positiveItems c).all v)) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, and_assoc] at ok
  have queue := ok.2.2.1
  cases ht : v c.tracker <;>
    simp [tracked, restored, queue, List.all_append, ht, laws.implication,
      laws.simplified, laws.negation, laws.conjunction]

theorem tracked_iff_false_item (c : Capture) (v : Valuation) (ok : check c = true)
    (laws : Laws c v) (base : restored c v = true) (active : v c.tracker = true) :
    tracked c v = true ↔ ∃ r ∈ positiveItems c, v r = false := by
  rw [tracked_eq c v ok laws, active, base]
  simp [List.not_all_eq_any_not]

theorem tracked_iff_remaining_false (c : Capture) (v : Valuation) (ok : check c = true)
    (laws : Laws c v) (base : restored c v = true) (active : v c.tracker = true)
    (known : List Nat) (valid : ∀ r ∈ known, v r = true) :
    tracked c v = true ↔ ∃ r ∈ positiveItems c, r ∉ known ∧ v r = false := by
  rw [tracked_iff_false_item c v ok laws base active]
  constructor
  · rintro ⟨r, hr, hv⟩
    exact ⟨r, hr, fun hk => by simp [valid r hk] at hv, hv⟩
  · rintro ⟨r, hr, _, hv⟩
    exact ⟨r, hr, hv⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Aggregate
