module

import Silmaril.Semantics.RelationSandwich.Category
import Silmaril.Semantics.RelationSandwich.Evidence

namespace Silmaril.Semantics.RelationSandwich.Checks

open TranslationCeiling

private def equivalent : SetRel Bool Bool := SetRel.id
private def knownEqual : SetRel Bool Bool := {p | p = (true, true)}
private def knownDistinct : SetRel Bool Bool := {p | p = (false, true)}

private def partialBounds : RelationSandwich Bool Bool :=
  evidenceEquiv.symm (knownEqual, knownDistinct)

theorem semantic_equivalence : Equivalence (fun a b => (a, b) ∈ equivalent) :=
  ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem knownEqual_sound : SoundOn ⊤ equivalent knownEqual := by
  rintro p ⟨_, hp⟩
  change p = (true, true) at hp
  subst p
  rfl

theorem knownEqual_not_equivalence : ¬ Equivalence (fun a b => (a, b) ∈ knownEqual) :=
  fun h => (by decide : (false, false) ≠ (true, true)) (h.refl false)

theorem partial_compatible : partialBounds.Compatible equivalent := by
  refine ⟨fun p hp => knownEqual_sound ⟨Set.mem_univ p, hp⟩, ?_⟩
  rintro ⟨a, b⟩ eq bad
  change (a, b) = (false, true) at bad
  cases bad
  exact Bool.noConfusion eq

theorem distinct_pair : (false, true) ∉ partialBounds.upper ∧ (false, true) ∉ equivalent :=
  ⟨fun h => h rfl, Bool.noConfusion⟩

/-- An undecided pair may be semantically equal. -/
theorem unknown_equal_pair :
    (false, false) ∉ partialBounds.lower ∧ (false, false) ∈ partialBounds.upper ∧
      (false, false) ∈ equivalent :=
  ⟨by
    change (false, false) ≠ (true, true)
    decide, by
    change (false, false) ≠ (false, true)
    decide, rfl⟩

private def sameClass (k : Fin 3) : SetRel (Fin 3) (Fin 3) :=
  {p | p.1 = k ↔ p.2 = k}

theorem sameClass_equivalence (k : Fin 3) : Equivalence (fun a b => (a, b) ∈ sameClass k) :=
  ⟨fun _ => Iff.rfl, fun h => h.symm, fun h j => h.trans j⟩

theorem equivalences_sup_not_transitive :
    ¬ IsTrans (Fin 3) (fun a b => (a, b) ∈ sameClass 2 ⊔ sameClass 0) := by
  intro h
  have h01 : ((0, 1) : Fin 3 × Fin 3) ∈ sameClass 2 := by
    change ((0 : Fin 3) = 2 ↔ (1 : Fin 3) = 2)
    decide
  have h12 : ((1, 2) : Fin 3 × Fin 3) ∈ sameClass 0 := by
    change ((1 : Fin 3) = 0 ↔ (2 : Fin 3) = 0)
    decide
  have h02 : ((0, 2) : Fin 3 × Fin 3) ∈ sameClass 2 ⊔ sameClass 0 :=
    h.trans _ _ _ (Or.inl h01) (Or.inr h12)
  change ((0 : Fin 3) = 2 ↔ (2 : Fin 3) = 2) ∨ ((0 : Fin 3) = 0 ↔ (2 : Fin 3) = 0) at h02
  exact h02.elim (fun h => (by decide : (0 : Fin 3) ≠ 2) (h.mpr rfl))
    (fun h => (by decide : (2 : Fin 3) ≠ 0) (h.mp rfl))

private def contradictory : RelationSandwich Bool Bool := partialBounds ⊔ lowerEmbedding knownDistinct

theorem contradiction : contradictory.Conflict (false, true) ∧
    ¬ ∃ R, contradictory.Compatible R :=
  have conflict : contradictory.Conflict (false, true) := ⟨Or.inr rfl, fun h => h.1 rfl⟩
  ⟨conflict, fun ⟨_, h⟩ => conflict.2 (h.2 (h.1 conflict.1))⟩

theorem collapse_contradiction : contradictory.collapseConflict = ⊤ :=
  collapseConflict_eq_top_iff.mpr (not_consistent_iff.mpr ⟨_, contradiction.1⟩)

theorem conflict_outside_profile :
    contradictory.ConsistentOn ({(true, true)} : SetRel Bool Bool) := by
  rintro p ⟨hp, _⟩
  change p = (true, true) at hp
  subst p
  refine ⟨rfl, ⟨?_, Set.mem_univ _⟩⟩
  change (true, true) ≠ (false, true)
  decide

theorem exact_semantics : (exactly equivalent).Exact ∧ ∃! R, (exactly equivalent).Compatible R :=
  ⟨rfl, exact_iff_existsUnique.mp rfl⟩

theorem consistent_without_semantic_coexistence :
    (exactly knownEqual).Consistent ∧ ¬ (exactly knownEqual).CompatibleOn ⊤ equivalent :=
  ⟨le_rfl, fun h => (by decide : (false, false) ≠ (true, true)) (h.2 ⟨Set.mem_univ _, rfl⟩)⟩

/-- A composite through an empty carrier has no witness even at the upper endpoint. -/
theorem lower_only_comp_empty :
    ¬ ((lowerEmbedding (⊥ : SetRel Unit Empty)).comp
      (lowerEmbedding (⊥ : SetRel Empty Unit))).LowerOnly := by
  intro h
  have hu : ((), ()) ∈ ((lowerEmbedding (⊥ : SetRel Unit Empty)).comp
      (lowerEmbedding (⊥ : SetRel Empty Unit))).upper := h.symm ▸ Set.mem_univ _
  obtain ⟨b, _, _⟩ := mem_upper_comp.mp hu
  exact nomatch b

/-- The upper embedding sends the relational identity to bounds with an empty lower endpoint. -/
theorem upper_embedding_id_ne_identity :
    upperEmbedding (OrderDual.toDual (SetRel.id : SetRel Bool Bool)) ≠ identity Bool := by
  intro h
  have he : (⊥ : SetRel Bool Bool) = SetRel.id := congrArg lower h
  have hp : (true, true) ∈ (⊥ : SetRel Bool Bool) := he.symm ▸ SetRel.mem_id.mpr rfl
  exact Set.notMem_empty _ hp

end Silmaril.Semantics.RelationSandwich.Checks
