module

public import Silmaril.Calculi.ForspCBPV.Defs

public section
namespace Silmaril.Calculi.ForspCBPV.Proofs

theorem arithmetic_correct {op a b c} (h : arithmetic op a b = some c) :
    op ≠ "quote" ∧ op ≠ "force" ∧ op.toList.head? ≠ some '#' ∧
    ∃ p, Forsp.lookup op Forsp.Reference.env = some (.prim p) ∧ ∀ e s w,
      Forsp.graph Forsp.Reference.handler p ⟨e, .data b :: .data a :: s, w⟩
        (.next, ⟨e, .data c :: s, w⟩) := by
  unfold arithmetic at h
  split at h
  · subst op
    cases h
    exact ⟨by decide, by decide, by decide, .sub, rfl, fun _ _ _ => rfl⟩
  · split at h
    · subst op
      cases h
      exact ⟨by decide, by decide, by decide, .mul, rfl, fun _ _ _ => rfl⟩
    · cases h

end Silmaril.Calculi.ForspCBPV.Proofs
