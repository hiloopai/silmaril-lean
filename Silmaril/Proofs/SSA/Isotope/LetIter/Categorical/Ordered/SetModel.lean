module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Defs
public import Silmaril.Raw.SSA.Isotope.LetIter.Semantics.Categorical.Agreement

/-! # Proofs: the powerset Kleisli model is ordered, with a strict refinement -/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.SetModel

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.LocallyNameless

theorem mem_bind {A B : Type} {s : SetM A} {f : A → SetM B} {b : B} :
    b ∈ SetM.run (s >>= f) ↔ ∃ a, a ∈ SetM.run s ∧ b ∈ SetM.run (f a) := by
  change b ∈ ⋃ a ∈ s.run, (f a).run ↔ _
  simp only [Set.mem_iUnion, exists_prop]

theorem mem_map {A B : Type} {s : SetM A} {f : A → B} {b : B} :
    b ∈ SetM.run (f <$> s) ↔ ∃ a, a ∈ SetM.run s ∧ f a = b := by
  change b ∈ f '' s.run ↔ _
  simp only [Set.mem_image]

theorem comp_mono {X Y Z : KS} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
    f ≫ g ≤ f' ≫ g' := by
  intro x z hz
  rw [Kleisli.Type.comp_of_eq_kleisliRight] at hz ⊢
  obtain ⟨y, hy, hz⟩ := mem_bind.1 hz
  exact mem_bind.2 ⟨y, hf x hy, hg y hz⟩

theorem whiskerLeft_mono (X : KS) {Y Z : KS} {f g : Y ⟶ Z} (h : f ≤ g) : X ◁ f ≤ X ◁ g := by
  intro p q hq
  change q ∈ SetM.run ((fun z => (p.1, z)) <$> f.of p.2) at hq
  change q ∈ SetM.run ((fun z => (p.1, z)) <$> g.of p.2)
  obtain ⟨z, hz, rfl⟩ := mem_map.1 hq
  exact mem_map.2 ⟨z, h p.2 hz, rfl⟩

theorem desc_mono {X Y Z : KS} {f f' : X ⟶ Z} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
    coprod.desc f g ≤ coprod.desc f' g' := by
  rw [← Kleisli.Type.coprodIsoSum_hom_sumElim, ← Kleisli.Type.coprodIsoSum_hom_sumElim]
  intro x z hz
  rw [Kleisli.Type.comp_of_eq_kleisliRight] at hz ⊢
  obtain ⟨s, hs, hz⟩ := mem_bind.1 hz
  refine mem_bind.2 ⟨s, hs, ?_⟩
  cases s with
  | inl a => exact hf a hz
  | inr b => exact hg b hz

theorem iterate_mono {X Y : KS} {f g : X ⟶ Y ⨿ X} (h : f ≤ g) :
    CategoryTheory.iterate f ≤ CategoryTheory.iterate g := by
  intro x y hy
  rw [Kleisli.Type.iterate_of] at hy ⊢
  change Silmaril.Elgot.Nondet.Runs _ x y at hy
  change Silmaril.Elgot.Nondet.Runs _ x y
  have hfg := comp_mono h (le_refl (Kleisli.Type.coprodIsoSum SetM Y X).hom)
  induction hy with
  | done hb => exact .done (hfg _ hb)
  | more ha _ ih => exact .more (hfg _ ha) ih

theorem setLaws_proof : Laws KS where
  comp_mono := comp_mono
  whiskerLeft_mono := whiskerLeft_mono
  desc_mono := desc_mono
  iterate_mono := iterate_mono

local notation "G0" => (Ctx.nil : Ctx Empty (Ty Empty))

theorem coh_proof : TypingCoherent (ν := Empty) JS MS Coin :=
  typingCoherent_ofType atoms coinModel

theorem run_inl_unit {n : Nat} {β : BoundCtx (Ty Empty) n}
    (d : Derivation Coin G0 β (.inl .unit) (Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit)) (p : (envObj MS G0 β : Type)) :
    SetM.run ((denote JS MS d).of p) = {Sum.inl PUnit.unit} := by
  rw [coh_proof d (.inl .unit)]
  obtain ⟨γ, ρ⟩ := p
  refine (congrArg SetM.run (denoteOfType_eq (Ty.denote atoms) coinModel _ γ ρ)).trans ?_
  ext z
  simp only [Derivation.denote, pure_bind]
  exact Iff.rfl

theorem run_flip {n : Nat} {β : BoundCtx (Ty Empty) n}
    (d : Derivation Coin G0 β (.op .flip .unit) (Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit)) (p : (envObj MS G0 β : Type)) :
    SetM.run ((denote JS MS d).of p) = {Sum.inl PUnit.unit, Sum.inr PUnit.unit} := by
  rw [coh_proof d (.op .unit)]
  obtain ⟨γ, ρ⟩ := p
  refine (congrArg SetM.run (denoteOfType_eq (Ty.denote atoms) coinModel _ γ ρ)).trans ?_
  ext z
  simp only [Derivation.denote]
  constructor
  · intro hz
    obtain ⟨u, hu, hz⟩ := mem_bind.1 hz
    exact hz
  · intro hz
    exact mem_bind.2 ⟨PUnit.unit, rfl, hz⟩

theorem flipRel_sound_proof {n : Nat} {β : BoundCtx (Ty Empty) n} {a b : Tm Empty Coin n} {A : Ty Empty}
    (h : flipRel β a b A) (da : Derivation Coin G0 β a A) (db : Derivation Coin G0 β b A) :
    denote JS MS da ≤ denote JS MS db := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  intro p z hz
  rw [run_inl_unit da p] at hz
  rw [run_flip db p]
  exact Or.inl hz

theorem flip_not_le_proof (da : Derivation Coin G0 .nil (.inl .unit) (Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit))
    (db : Derivation Coin G0 .nil (.op .flip .unit) (Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit)) :
    ¬ denote JS MS db ≤ denote JS MS da := by
  intro h
  let p : (envObj MS G0 .nil : Type) := (PUnit.unit, PUnit.unit)
  have h' := h p
  rw [run_flip db, run_inl_unit da] at h'
  have := h' (show (Sum.inr PUnit.unit : PUnit ⊕ PUnit) ∈
    ({Sum.inl PUnit.unit, Sum.inr PUnit.unit} : Set (PUnit ⊕ PUnit)) from Or.inr rfl)
  exact Sum.inr_ne_inl (Set.mem_singleton_iff.1 this)

/-! Packed single-exit forms, as produced by `encodeRegion` for one exit label. -/

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
local notation "E1" => Silmaril.coprod C2 (Silmaril.empty : Ty Empty)

theorem run_exit_inl {n : Nat} {β : BoundCtx (Ty Empty) n}
    (d : Derivation Coin G0 β (.inl (.inl .unit)) E1) (p : (envObj MS G0 β : Type)) :
    SetM.run ((denote JS MS d).of p) = {Sum.inl (Sum.inl PUnit.unit)} := by
  rw [coh_proof d (.inl (.inl .unit))]
  obtain ⟨γ, ρ⟩ := p
  refine (congrArg SetM.run (denoteOfType_eq (Ty.denote atoms) coinModel _ γ ρ)).trans ?_
  ext z
  simp only [Derivation.denote, pure_bind]
  exact Iff.rfl

theorem run_exit_flip {n : Nat} {β : BoundCtx (Ty Empty) n}
    (d : Derivation Coin G0 β (.inl (.op .flip .unit)) E1) (p : (envObj MS G0 β : Type)) :
    SetM.run ((denote JS MS d).of p) =
      {Sum.inl (Sum.inl PUnit.unit), Sum.inl (Sum.inr PUnit.unit)} := by
  rw [coh_proof d (.inl (.op .unit))]
  obtain ⟨γ, ρ⟩ := p
  refine (congrArg SetM.run (denoteOfType_eq (Ty.denote atoms) coinModel _ γ ρ)).trans ?_
  ext z
  simp only [Derivation.denote]
  constructor
  · intro hz
    obtain ⟨w, hw, hz⟩ := mem_bind.1 hz
    obtain ⟨u, -, hw⟩ := mem_bind.1 hw
    rcases hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · intro hz
    rcases hz with rfl | rfl
    · exact mem_bind.2 ⟨Sum.inl PUnit.unit, mem_bind.2 ⟨PUnit.unit, rfl, Or.inl rfl⟩, rfl⟩
    · exact mem_bind.2 ⟨Sum.inr PUnit.unit, mem_bind.2 ⟨PUnit.unit, rfl, Or.inr rfl⟩, rfl⟩

theorem exit_flip_not_le_proof (da : Derivation Coin G0 .nil (.inl (.inl .unit)) E1)
    (db : Derivation Coin G0 .nil (.inl (.op .flip .unit)) E1) :
    ¬ denote JS MS db ≤ denote JS MS da := by
  intro h
  let p : (envObj MS G0 .nil : Type) := (PUnit.unit, PUnit.unit)
  have h' := h p
  rw [run_exit_flip db, run_exit_inl da] at h'
  have := h' (show (Sum.inl (Sum.inr PUnit.unit) : (PUnit ⊕ PUnit) ⊕ PEmpty) ∈
    ({Sum.inl (Sum.inl PUnit.unit), Sum.inl (Sum.inr PUnit.unit)} : Set ((PUnit ⊕ PUnit) ⊕ PEmpty))
    from Or.inr rfl)
  exact Sum.inr_ne_inl (Sum.inl_injective (Set.mem_singleton_iff.1 this))

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.SetModel
