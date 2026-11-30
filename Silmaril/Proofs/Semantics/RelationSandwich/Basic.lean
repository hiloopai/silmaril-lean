module

public import Silmaril.Semantics.RelationSandwich.Defs

public section

namespace Silmaril.Proofs.Semantics.RelationSandwich

open Silmaril.Semantics RelationSandwich TranslationCeiling

variable {A B C : Type*} {S : RelationSandwich A B} {P R V H : SetRel A B}

theorem compatibleOn_iff : S.CompatibleOn P R ↔ (S.restrict P).Compatible (P ⊓ R) := by
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨le_inf inf_le_left hl, le_inf inf_le_left hu⟩
  · rintro ⟨hl, hu⟩
    exact ⟨hl.trans inf_le_right, hu.trans inf_le_right⟩

theorem relativeSoundOn_upper_iff (h : S.ConsistentOn P) :
    (∀ R, S.CompatibleOn P R → RelativeSoundOn P V R H) ↔
      RelativeSoundOn P V S.upper H := by
  constructor
  · intro sound
    exact sound _ ⟨h.trans inf_le_right, inf_le_right⟩
  · intro sound R compatible p hp
    exact sound ⟨hp.1, compatible.2 ⟨hp.1.1, hp.2⟩⟩

theorem compatibleOn_sound_exists :
    (∃ R, S.CompatibleOn P R ∧ SoundOn P V R) ↔
      S.ConsistentOn P ∧ SoundOn P V S.lower := by
  constructor
  · rintro ⟨R, compatible, sound⟩
    have h := compatibleOn_iff.mp compatible
    exact ⟨h.1.trans h.2, fun _ hp => sound (h.1 hp)⟩
  · rintro ⟨consistent, sound⟩
    exact ⟨S.lower, ⟨inf_le_right, consistent.trans inf_le_right⟩, sound⟩

theorem lowerEmbedding_comp [Nonempty B] (R : SetRel A B) (Q : SetRel B C) :
    (lowerEmbedding R).comp (lowerEmbedding Q) = lowerEmbedding (R.comp Q) := by
  refine Prod.ext rfl ?_
  change (⊤ : SetRel A B).comp (⊤ : SetRel B C) = (⊤ : SetRel A C)
  apply le_antisymm le_top
  obtain ⟨b⟩ := ‹Nonempty B›
  rintro ⟨a, c⟩ _
  exact ⟨b, Set.mem_univ (a, b), Set.mem_univ (b, c)⟩

theorem collapseConflict_mono : Monotone (collapseConflict : RelationSandwich A B → _) := by
  classical
  intro S T h
  by_cases ht : T.Consistent
  · have hs : S.Consistent := h.1.trans (ht.trans h.2)
    rw [collapseConflict, dite_eq_left hs, collapseConflict, dite_eq_left ht, WithTop.coe_le_coe]
    exact h
  · simp [collapseConflict, ht]

theorem collapseConflict_eq_top_iff : collapseConflict S = ⊤ ↔ ¬ S.Consistent := by
  classical
  by_cases h : S.Consistent
  · simp [collapseConflict, h]
  · simp [collapseConflict, h]

theorem collapseConflict_le_coe_iff (S : RelationSandwich A B) (W : ConsistentBounds A B) :
    collapseConflict S ≤ (W : WithTop (ConsistentBounds A B)) ↔ S ≤ W.val := by
  classical
  by_cases h : S.Consistent
  · rw [collapseConflict, dite_eq_left h, WithTop.coe_le_coe]
    rfl
  · have hn : ¬ S ≤ W.val := fun le => h (le.1.trans (W.property.trans le.2))
    simp [collapseConflict, h, hn]

end Silmaril.Proofs.Semantics.RelationSandwich
