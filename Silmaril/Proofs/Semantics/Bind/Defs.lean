module

public import Silmaril.Semantics.Bind.Defs
public import Silmaril.Prelude.ChoiceMonad.Concrete.Thms
public import Silmaril.Prelude.NSet.Thms
public import Mathlib.Data.Set.Lattice.Order

/-! # Longer proofs for `Silmaril.Semantics.Bind.Thms`

All results in this file are re-exported (restated) in `Silmaril.Semantics.Bind.Thms`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Bind

open Silmaril Set

universe u

variable {α β : Type u}

-- ============================================================
-- NSet: sup preservation in the computation
-- ============================================================

/-- Bind in `NSet` distributes over sup (union) in the left argument.
Proof: by `SetLike.coe_injective`, then `Set.biUnion_union` at the Set level. -/
theorem nset_bind_sup_comp (s t : NSet α) (f : α → NSet β) :
    NSet.bind (s ⊔ t) f = NSet.bind s f ⊔ NSet.bind t f := by
  apply SetLike.coe_injective
  simp only [NSet.coe_bind, NSet.coe_sup]
  ext b
  simp only [mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨a, ha | ha, hb⟩
    · exact Or.inl ⟨a, ha, hb⟩
    · exact Or.inr ⟨a, ha, hb⟩
  · rintro (⟨a, ha, hb⟩ | ⟨a, ha, hb⟩)
    · exact ⟨a, Or.inl ha, hb⟩
    · exact ⟨a, Or.inr ha, hb⟩

-- ============================================================
-- NSet: sup preservation in the continuation
-- ============================================================

/-- Bind in `NSet` distributes over pointwise sup (union) in the right argument.
Proof: by `SetLike.coe_injective`, then distributivity at the Set level. -/
theorem nset_bind_sup_cont (s : NSet α) (f g : α → NSet β) :
    NSet.bind s (fun a => f a ⊔ g a) = NSet.bind s f ⊔ NSet.bind s g := by
  apply SetLike.coe_injective
  simp only [NSet.coe_bind, NSet.coe_sup]
  ext b
  simp only [mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨a, ha, hb | hb⟩
    · exact Or.inl ⟨a, ha, hb⟩
    · exact Or.inr ⟨a, ha, hb⟩
  · rintro (⟨a, ha, hb⟩ | ⟨a, ha, hb⟩)
    · exact ⟨a, ha, Or.inl hb⟩
    · exact ⟨a, ha, Or.inr hb⟩

-- ============================================================
-- NSet: singleton is minimal
-- ============================================================

/-- No `NSet` element is strictly below `NSet.singleton a`.
Proof: any element of `NSet` that is below `{a}` must be nonempty and thus equal `{a}`. -/
theorem nset_pure_minimal (a : α) (x : NSet α) : ¬ (x < NSet.singleton a) := by
  intro hlt
  have hle : (x : Set α) ⊆ (NSet.singleton a : Set α) := SetLike.coe_subset_coe.mpr hlt.le
  have hne : x ≠ NSet.singleton a := hlt.ne
  apply hne
  apply SetLike.coe_injective
  ext b
  simp only [NSet.coe_singleton]
  constructor
  · exact fun hb => Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp (hle hb))
  · intro hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    -- show a ∈ x using nonemptiness + x ⊆ {a}
    rcases x.nonempty with ⟨c, hc⟩
    -- hle applied to hc : c ∈ x gives c ∈ (NSet.singleton a : Set α) = {a}
    have hca := hle hc  -- hca : c ∈ (NSet.singleton a : Set α)
    rw [NSet.coe_singleton, Set.mem_singleton_iff] at hca
    exact hca ▸ hc

theorem nset_pure_not_maximal :
    ¬ Silmaril.Semantics.Bind.PureMaximalFiber NSet := by
  intro ⟨h⟩
  apply h (ULift.up false : ULift Bool)
      (NSet.singleton (ULift.up false) ⊔ NSet.singleton (ULift.up true))
  show NSet.singleton (ULift.up false : ULift Bool) <
      NSet.singleton (ULift.up false) ⊔ NSet.singleton (ULift.up true)
  constructor
  · exact le_sup_left
  · intro heq
    have hcoe := SetLike.coe_subset_coe.mpr (le_trans le_sup_right heq)
    have hmem : (ULift.up true : ULift Bool) ∈ ({ULift.up false} : Set _) :=
      NSet.coe_singleton (ULift.up false) ▸
        hcoe (NSet.coe_singleton (ULift.up true) ▸ Set.mem_singleton _)
    exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)

end Silmaril.Proofs.Semantics.Bind
