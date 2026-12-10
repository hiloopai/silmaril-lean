module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Tests

public section

namespace Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs

open HOLLight Semantics OmegaCompletePartialOrder Examples

universe u

theorem fixId_valid (M : ((rooms.{u} axioms).obj signature).Mod) :
    ((rooms.{u} axioms).obj signature).Sat M fixId.{u}.sentence := by
  obtain ⟨N, rfl⟩ := (modelEquiv _).surjective M
  apply (HOLCF.valid_closed fixId N.val).mpr
  have hr : Nonempty (Representation (read N.val)) := N.property le_rfl
  obtain ⟨r⟩ := hr
  let _ := r.cpo
  let _ := r.pointed
  let g : Model.domain N.val →𝒄 Model.domain N.val := ContinuousHom.id
  change (read N.val).fix ((read N.val).abs g) = (read N.val).bottom
  rw [r.fix, r.abs, r.maps.apply_symm_apply, r.bottom]
  exact le_antisymm (Domain.fix_le le_rfl) bot_le

theorem successor_fix : (standard ℕ∞).fix successor = ⊤ := by
  change Domain.fix successor = ⊤
  by_contra hn
  have h : Domain.fix successor + 1 ≤ Domain.fix successor := (Domain.fix_eq successor).le
  exact lt_irrefl _ ((ENat.add_one_le_iff hn).mp h)

theorem fails_ind : ¬ Pure.Valid (Isabelle.HOL.expand omegaModel.val) unguardedInd.sentence := by
  intro h
  let P : ℕ∞ → Carrier.bool := fun x => Carrier.ofProp (x ≠ ⊤)
  have hi := (HOLCF.valid_closed unguardedInd _).mp h successor P
  change Carrier.Truth (P 0) → (∀ x, Carrier.Truth (P x) → Carrier.Truth (P (x + 1))) →
    Carrier.Truth (P ((standard ℕ∞).fix successor)) at hi
  simp only [P, Carrier.truth_ofProp, successor_fix] at hi
  exact hi (by simp) (by simp) rfl

theorem fails_beta : ¬ Pure.Valid (Isabelle.HOL.expand omegaModel.val) monotoneBeta.sentence := by
  intro h
  let f := Domain.collapse
  let g := (standard ℕ∞).abs f
  have hb := (HOLCF.valid_closed monotoneBeta _).mp h f
  change (∀ x y : ℕ∞, Carrier.Truth (Carrier.ofProp (x ≤ y)) →
    Carrier.Truth (Carrier.ofProp (f x ≤ f y))) → ∀ x, g x = f x at hb
  simp only [Carrier.truth_ofProp] at hb
  have he : ⇑g = Domain.collapse := funext (hb fun _ _ hxy => Domain.collapse_monotone hxy)
  exact Domain.collapse_not_continuous (he ▸ g.ωScottContinuous)

theorem fails_unfolding : ¬ Pure.Valid (Isabelle.HOL.expand badFix) Rule.fixEq.sentence := by
  intro h
  have hb := (HOLCF.rule_valid _ _).mp h successor
  change (0 : ℕ∞) = 0 + 1 at hb
  simp at hb

end Silmaril.Logic.Isabelle.Logics.HOLCF.Proofs
