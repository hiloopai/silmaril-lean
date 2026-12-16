module

public import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Region

/-! Test the live part of a possible S2 failure with completely unrestricted exits. -/

public section

namespace SSA.BasePreservation.ChangeExits.Proofs
open Ref SSA.Std BaseStructure Escape RecordSaturation CallDomain

variable {N : Type} [DecidableEq N] [Infinite N]

theorem test_iff (s : Site N) (l : Proven (wk Addr s.left)) (r : Proven (wk Addr s.right)) :
    Proven (AddressTest.freshComparison s) ↔ Proven (test s) := by
  let P := (s.P.star s.F).wk (A := Addr)
  have hp : (P.and Assn.fresh).Entails P := fun _ _ a => a.1
  exact saturated_iff (.conseq l hp) (.conseq r hp)

theorem site_iff (s : Site N) (c : Proven (wk Addr s.produce)) (l : Proven (wk Addr s.left))
    (r : Proven (wk Addr s.right)) : Proven (wk Addr s.equation) ↔ Proven (test (core s)) := by
  obtain ⟨_, _, dl, dr, h⟩ := AddressTest.core_iff s c l r
  exact h.trans (test_iff _ dl dr)

theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
    (∀ s : Site N, AlwaysLive s → (∃ γ, (s.P.sat γ).Nonempty) →
      Proven (wk Addr s.produce) → Proven (wk Addr s.left) → Proven (wk Addr s.right) → Proven (test s)) := by
  rw [AddressTest.weakening_iff]
  exact ⟨fun h s a i c l r => (test_iff s l r).mp (h s a i c l r),
    fun h s a i c l r => (test_iff s l r).mpr (h s a i c l r)⟩

theorem failure {j : Site.J N} {A : sig.Ty} (h : Proven j) (b : ¬ Proven (wk A j)) :
    ∃ s : Site N, AlwaysLive s ∧ (∃ γ, (s.P.sat γ).Nonempty) ∧
      Proven (wk Addr s.produce) ∧ Proven (wk Addr s.left) ∧ Proven (wk Addr s.right) ∧
      Proven s.equation ∧ ¬ Proven (test s) := by
  obtain ⟨s, a, i, c, l, r, e, bad, _⟩ := AddressTest.failure h b
  exact ⟨s, a, i, c, l, r, e, fun p => bad ((test_iff s l r).mpr p)⟩

end SSA.BasePreservation.ChangeExits.Proofs
