module

public import Silmaril.Logic.Isabelle.Logics.LCF.Domains.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.LCF

open OmegaCompletePartialOrder Silmaril.Semantics.Domain Silmaril.Logic.Isabelle.Logics.LCF

variable {A B C : DomainCat.{0}}

theorem inl_continuous : ωScottContinuous (inl : A → StrictSum A B) := by
  refine ωScottContinuous_of_le (fun _ _ h => ⟨h, le_rfl⟩) fun _ => ?_
  exact ⟨le_rfl, bot_le⟩

theorem inr_continuous : ωScottContinuous (inr : B → StrictSum A B) := by
  refine ωScottContinuous_of_le (fun _ _ h => ⟨le_rfl, h⟩) fun _ => ?_
  exact ⟨bot_le, le_rfl⟩

theorem exhaustion (z : StrictSum A B) :
    z = ⊥ ∨ (∃ x, x ≠ ⊥ ∧ z = inl x) ∨ (∃ y, y ≠ ⊥ ∧ z = inr y) := by
  rcases z with ⟨⟨x, y⟩, h⟩
  change x = ⊥ ∨ y = ⊥ at h
  by_cases hx : x = ⊥
  · subst x
    by_cases hy : y = ⊥
    · subst y; exact .inl rfl
    · exact .inr (.inr ⟨y, hy, rfl⟩)
  · have := h.resolve_left hx
    subst y
    exact .inr (.inl ⟨x, hx, rfl⟩)

private theorem persists {x y : A} (h : x ≤ y) (hx : x ≠ ⊥) : y ≠ ⊥ :=
  fun hy => hx (le_antisymm (h.trans hy.le) bot_le)

/-- A non-bottom test at the supremum already holds on a tail of the chain. -/
private theorem branch {X : Type} [OmegaCompletePartialOrder X] {d : X → A} {f g : X → C}
    (hd : ωScottContinuous d) (hf : ωScottContinuous f) (hg : Monotone g)
    (agrees : ∀ x, d x ≠ ⊥ → g x = f x) (c : Chain X) (h : d (ωSup c) ≠ ⊥) :
    g (ωSup c) ≤ ωSup (c.map ⟨g, hg⟩) := by
  have hit : ∃ n, d (c n) ≠ ⊥ := by
    by_contra! never
    apply h
    rw [hd.map_ωSup]
    exact le_antisymm (ωSup_le _ _ fun n => (never n).le) bot_le
  obtain ⟨k, hk⟩ := hit
  rw [agrees _ h, hf.map_ωSup]
  refine ωSup_le _ _ fun n => le_ωSup_of_le (max n k) ?_
  change f (c n) ≤ g (c (max n k))
  rw [agrees (c (max n k)) (persists (hd.monotone (c.monotone (le_max_right n k))) hk)]
  exact hf.monotone (c.monotone (le_max_left n k))

theorem when_continuous : ωScottContinuous (whenFun : WhenInput A B C → C) := by
  let L := fun p : WhenInput A B C => p.2.2.val.1
  let R := fun p : WhenInput A B C => p.2.2.val.2
  have hv : ωScottContinuous (fun p : WhenInput A B C => p.2.2.val) :=
    (axes_closed A B).ωScottContinuous_val.comp (Prod.ωScottContinuous_snd.comp Prod.ωScottContinuous_snd)
  have hl : ωScottContinuous L := Prod.ωScottContinuous_fst.comp hv
  have hr : ωScottContinuous R := Prod.ωScottContinuous_snd.comp hv
  have hf : ωScottContinuous (fun p : WhenInput A B C => p.1 (L p)) :=
    ContinuousHom.ωScottContinuous_apply Prod.ωScottContinuous_fst hl
  have hg : ωScottContinuous (fun p : WhenInput A B C => p.2.1 (R p)) :=
    ContinuousHom.ωScottContinuous_apply (Prod.ωScottContinuous_fst.comp Prod.ωScottContinuous_snd) hr
  have left : ∀ p, L p ≠ ⊥ → whenFun p = p.1 (L p) := fun _ h => ite_eq_left h
  have right : ∀ p, R p ≠ ⊥ → whenFun p = p.2.1 (R p) := by
    intro p h
    have k : L p = ⊥ := p.2.2.property.resolve_right h
    exact (ite_eq_right (not_not.mpr k)).trans (ite_eq_left h)
  have zero : ∀ p, L p = ⊥ → R p = ⊥ → whenFun p = ⊥ :=
    fun _ h k => (ite_eq_right (not_not.mpr h)).trans (ite_eq_right (not_not.mpr k))
  have hm : Monotone (whenFun : WhenInput A B C → C) := by
    intro x y h
    by_cases a : L x ≠ ⊥
    · rw [left x a, left y (persists (hl.monotone h) a)]; exact hf.monotone h
    by_cases b : R x ≠ ⊥
    · rw [right x b, right y (persists (hr.monotone h) b)]; exact hg.monotone h
    rw [zero x (not_not.mp a) (not_not.mp b)]
    exact bot_le
  refine ωScottContinuous_of_le hm fun c => ?_
  by_cases a : L (ωSup c) ≠ ⊥
  · exact branch hl hf hm left c a
  by_cases b : R (ωSup c) ≠ ⊥
  · exact branch hr hg hm right c b
  rw [zero _ (not_not.mp a) (not_not.mp b)]
  exact bot_le

end Silmaril.Proofs.Logic.Isabelle.Logics.LCF
