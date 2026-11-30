module

public import Silmaril.Semantics.RelationSandwich.Thms
public import Mathlib.Order.Hom.Set

/-! Positive and negative information about a relation, globally and on a profile. -/

@[expose] public section

namespace Silmaril.Semantics.RelationSandwich

open TranslationCeiling

variable {A B : Type*}

/-- Positive and negative facts, ordered by inclusion in both coordinates. -/
abbrev Evidence (A B : Type*) := SetRel A B × SetRel A B

/-- A required relation becomes positive evidence, and the complement of the
allowed relation becomes negative evidence. -/
def evidenceEquiv : RelationSandwich A B ≃o Evidence A B :=
  (OrderIso.refl _).prodCongr (OrderIso.compl _).symm

@[simp] theorem evidenceEquiv_apply (S : RelationSandwich A B) :
    evidenceEquiv S = (S.lower, S.upperᶜ) := rfl

@[simp] theorem evidenceEquiv_symm_apply (E D : SetRel A B) :
    evidenceEquiv.symm (E, D) = bounds E Dᶜ := rfl

theorem consistent_iff_disjoint (S : RelationSandwich A B) :
    S.Consistent ↔ Disjoint (evidenceEquiv S).1 (evidenceEquiv S).2 :=
  disjoint_compl_right_iff.symm

/-- Consistent bounds correspond, with their refinement order, to disjoint
positive and negative evidence. -/
def consistentEvidenceEquiv :
    ConsistentBounds A B ≃o {I : Evidence A B // Disjoint I.1 I.2} where
  toEquiv := evidenceEquiv.toEquiv.subtypeEquiv consistent_iff_disjoint
  map_rel_iff' := evidenceEquiv.map_rel_iff

abbrev ScopedBounds (P : SetRel A B) := {S : RelationSandwich A B // S.lower ≤ P ∧ S.upper ≤ P}

abbrev ScopedEvidence (P : SetRel A B) := {I : Evidence A B // I.1 ≤ P ∧ I.2 ≤ P}

def onProfile (S : RelationSandwich A B) (P : SetRel A B) : ScopedBounds P :=
  ⟨S.restrict P, inf_le_left, inf_le_left⟩

/-- Within the profile, the complement is relative to that profile. -/
def scopedEvidenceEquiv (P : SetRel A B) : ScopedBounds P ≃o ScopedEvidence P where
  toFun S := ⟨(S.val.lower, P \ S.val.upper), S.property.1, sdiff_le⟩
  invFun I := ⟨bounds I.val.1 (P \ I.val.2), I.property.1, sdiff_le⟩
  left_inv S := Subtype.ext (Prod.ext rfl (sdiff_sdiff_eq_self S.property.2))
  right_inv I := Subtype.ext (Prod.ext rfl (sdiff_sdiff_eq_self I.property.2))
  map_rel_iff' {S T} := and_congr Iff.rfl (sdiff_le_sdiff_iff_le S.property.2 T.property.2)

theorem scoped_consistent_iff_disjoint {P : SetRel A B} (S : ScopedBounds P) :
    S.val.Consistent ↔ Disjoint (scopedEvidenceEquiv P S).val.1 (scopedEvidenceEquiv P S).val.2 :=
  (disjoint_sdiff_iff_le S.property.1 S.property.2).symm

/-- Consistency on the profile corresponds to disjoint evidence within it. -/
def scopedConsistentEvidenceEquiv (P : SetRel A B) :
    {S : ScopedBounds P // S.val.Consistent} ≃o
      {I : ScopedEvidence P // Disjoint I.val.1 I.val.2} where
  toEquiv := (scopedEvidenceEquiv P).toEquiv.subtypeEquiv scoped_consistent_iff_disjoint
  map_rel_iff' := (scopedEvidenceEquiv P).map_rel_iff

theorem scopedEvidenceEquiv_onProfile (S : RelationSandwich A B) (P : SetRel A B) :
    (scopedEvidenceEquiv P (S.onProfile P)).val = (P ⊓ S.lower, P ⊓ S.upperᶜ) := by
  change (P ⊓ S.lower, P \ (P ⊓ S.upper)) = _
  rw [sdiff_inf, sdiff_self, bot_sup_eq, sdiff_eq]

theorem consistentOn_iff_disjoint (S : RelationSandwich A B) (P : SetRel A B) :
    S.ConsistentOn P ↔ Disjoint (P ⊓ S.lower) (P ⊓ S.upperᶜ) := by
  change (S.onProfile P).val.Consistent ↔ _
  rw [scoped_consistent_iff_disjoint, scopedEvidenceEquiv_onProfile]

theorem restrict_le_iff (S T : RelationSandwich A B) (P : SetRel A B) :
    S.restrict P ≤ T.restrict P ↔ P ⊓ S.lower ≤ P ⊓ T.lower ∧ P ⊓ S.upperᶜ ≤ P ⊓ T.upperᶜ := by
  have h := (scopedEvidenceEquiv P).map_rel_iff (a := S.onProfile P) (b := T.onProfile P)
  change (scopedEvidenceEquiv P (S.onProfile P)).val ≤ (scopedEvidenceEquiv P (T.onProfile P)).val
    ↔ S.restrict P ≤ T.restrict P at h
  rw [scopedEvidenceEquiv_onProfile, scopedEvidenceEquiv_onProfile] at h
  exact h.symm

/-- Coexistence with the given validity relation requires semantic soundness of
the positive evidence and absence of negative evidence on valid profiled pairs. -/
theorem compatibleOn_evidence_iff (P V E D : SetRel A B) :
    (evidenceEquiv.symm (E, D)).CompatibleOn P V ↔
      SoundOn P V E ∧ Disjoint (P ⊓ V) D :=
  and_congr Iff.rfl le_compl_iff_disjoint_right

end Silmaril.Semantics.RelationSandwich
