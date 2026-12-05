module

public import Silmaril.Prelude.Cellwise.Agreement.Defs

@[expose] public section

namespace Silmaril.Proofs.Prelude.Cellwise.Agreement

open Silmaril.Cellwise

universe u v

variable {α : Type u} {β : Type v}

theorem agreeOn_refl (region : Set Nat) (point : Point α) : AgreeOn region point point := by
  intro i hi
  rfl

theorem agreeOn_symm {region : Set Nat} {left right : Point α} :
    AgreeOn region left right → AgreeOn region right left := by
  intro h i hi
  exact (h i hi).symm

theorem agreeOn_trans {region : Set Nat} {left middle right : Point α} :
    AgreeOn region left middle → AgreeOn region middle right → AgreeOn region left right := by
  intro h₁ h₂ i hi
  exact (h₁ i hi).trans (h₂ i hi)

theorem agreeOn_union {left right : Point α} {a b : Set Nat} :
    AgreeOn (a ∪ b) left right ↔ AgreeOn a left right ∧ AgreeOn b left right := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨ha, hb⟩ i hi
    exact hi.elim (ha i) (hb i)

theorem agreeOn_mono {left right : Point α} {small large : Set Nat}
    (h : small ⊆ large) (agreement : AgreeOn large left right) :
    AgreeOn small left right := by
  intro i hi
  exact agreement i (h hi)

theorem agreeOn_range_empty (left right : Point α) (start : Nat) :
    AgreeOn (Range start start) left right := by
  intro i hi
  simp [Range] at hi

theorem agreeOn_range_split (left right : Point α) (start middle stop : Nat)
    (h₁ : start ≤ middle) (h₂ : middle ≤ stop) :
    AgreeOn (Range start stop) left right ↔
      AgreeOn (Range start middle) left right ∧ AgreeOn (Range middle stop) left right := by
  constructor
  · intro h
    constructor
    · exact agreeOn_mono (by intro i hi; exact ⟨hi.1, Nat.le_trans hi.2 h₂⟩) h
    · exact agreeOn_mono (by intro i hi; exact ⟨Nat.le_trans h₁ hi.1, hi.2⟩) h
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hmi : i < middle
    · exact h₁ i ⟨hi.1, hmi⟩
    · exact h₂ i ⟨Nat.le_of_not_gt hmi, hi.2⟩

theorem agreeOn_range_adjacent (left right : Point α) (start middle stop : Nat) :
    start ≤ middle → middle ≤ stop →
    AgreeOn (Range start middle) left right → AgreeOn (Range middle stop) left right →
      AgreeOn (Range start stop) left right := by
  intro hs hm h₁ h₂
  exact (agreeOn_range_split left right start middle stop hs hm).2 ⟨h₁, h₂⟩

theorem agreeOn_range_of_le (left right : Point α) {start stop : Nat} (h : stop ≤ start) :
    AgreeOn (Range start stop) left right := by
  intro i hi
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h hi.1) hi.2)

theorem agreeOn_restrict_iff {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔ restrict region left = restrict region right := by
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ region
    · simp [restrict, hi, h i hi]
    · simp [restrict, hi]
  · intro h i hi
    have := congrFun h i
    simpa [restrict, hi] using this

theorem subOn_refl (region : Set Nat) (point : Point α) : SubOn region point point := by
  intro i hi x hx
  exact hx

theorem subOn_trans {region : Set Nat} {left middle right : Point α} :
    SubOn region left middle → SubOn region middle right → SubOn region left right := by
  intro h₁ h₂ i hi x hx
  exact h₂ i hi (h₁ i hi hx)

theorem sameDefinedOn_refl (region : Set Nat) (point : Point α) :
    SameDefinedOn region point point := by
  intro i hi
  rfl

theorem sameDefinedOn_symm {region : Set Nat} {left right : Point α} :
    SameDefinedOn region left right → SameDefinedOn region right left := by
  intro h i hi
  exact (h i hi).symm

theorem sameDefinedOn_trans {region : Set Nat} {left middle right : Point α} :
    SameDefinedOn region left middle → SameDefinedOn region middle right →
      SameDefinedOn region left right := by
  intro h₁ h₂ i hi
  exact (h₁ i hi).trans (h₂ i hi)

theorem refinesOnSameSupport_iff {region : Set Nat} {left right : Point α} :
    RefinesOnSameSupport region left right ↔
      SubOn region left right ∧ SameDefinedOn region left right := Iff.rfl

theorem onDefinedLeft_of_agreeOn {region : Set Nat} {left right : Point α}
    (h : AgreeOn region left right) : OnDefinedLeft region left right := by
  intro i hi _
  exact h i hi

theorem overlapAgreesOn_of_agreeOn {region : Set Nat} {left right : Point α}
    (h : AgreeOn region left right) : OverlapAgreesOn region left right := by
  intro i hi _ _
  exact h i hi

theorem agreeOn_of_sameDefinedOn_overlap {region : Set Nat} {left right : Point α}
    (hs : SameDefinedOn region left right) (ho : OverlapAgreesOn region left right) :
    AgreeOn region left right := by
  intro i hi
  by_cases hl : (left i).Nonempty
  · exact ho i hi hl ((hs i hi).1 hl)
  · have hr : ¬(right i).Nonempty := fun h => hl ((hs i hi).2 h)
    exact Set.not_nonempty_iff_eq_empty.mp hl ▸ Set.not_nonempty_iff_eq_empty.mp hr ▸ rfl

theorem agreeOn_univ_iff_eq {left right : Point α} :
    AgreeOn Set.univ left right ↔ left = right := by
  constructor
  · intro h
    funext i
    exact h i (Set.mem_univ i)
  · intro h
    exact h ▸ agreeOn_refl Set.univ right

theorem agreeOn_iff_singleton_restrictions {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔ ∀ i, i ∈ region → AgreeOn ({i} : Set Nat) left right := by
  constructor
  · intro h i hi
    exact agreeOn_mono (Set.singleton_subset_iff.mpr hi) h
  · intro h i hi
    exact (h i hi) i (Set.mem_singleton i)

theorem agreeOn_of_compatibleOn_sameDefined {region : Set Nat} {left right : Point α}
    (hs : SameDefinedOn region left right) (hc : CompatibleOn region left right) :
    AgreeOn region left right := agreeOn_of_sameDefinedOn_overlap hs hc

theorem agreeOn_of_compatibleOn_total {region : Set Nat} {left right : Point α}
    (hc : CompatibleOn region left right) (tl : TotalOn region left)
    (tr : TotalOn region right) :
    AgreeOn region left right := by
  intro i hi
  exact hc i hi (tl i hi) (tr i hi)

theorem agreeOn_of_refinesOnSameSupport {region : Set Nat} {left right : Point α}
    (h : RefinesOnSameSupport region left right) (reverse : SubOn region right left) :
    AgreeOn region left right := by
  intro i hi
  apply Set.Subset.antisymm
  · exact h.1 i hi
  · exact reverse i hi

theorem agreeOn_iff_subOn_of_deterministic {region : Set Nat} {left right : Point α}
    (_dl : Deterministic left) (dr : Deterministic right)
    (hs : SameDefinedOn region left right) :
    AgreeOn region left right ↔ SubOn region left right := by
  constructor
  · intro h i hi x hx
    exact h i hi ▸ hx
  · intro h i hi
    apply Set.Subset.antisymm
    · exact h i hi
    · intro y hy
      have hl : (left i).Nonempty := (hs i hi).2 ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hl
      have hx' : x ∈ right i := h i hi hx
      exact (dr i hx' hy).symm ▸ hx

theorem agreeOn_singleton_iff {left right : Point α} {i : Nat} :
    AgreeOn ({i} : Set Nat) left right ↔ left i = right i := by
  constructor
  · intro h
    exact h i (Set.mem_singleton i)
  · intro h j hj
    have : j = i := by simpa [Set.mem_singleton_iff] using hj
    subst i
    exact h

theorem agreeOn_iff_mutual_subOn {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔ SubOn region left right ∧ SubOn region right left := by
  constructor
  · intro h
    exact ⟨fun i hi x hx => h i hi ▸ hx, fun i hi x hx => (h i hi).symm ▸ hx⟩
  · rintro ⟨h₁, h₂⟩ i hi
    exact Set.Subset.antisymm (h₁ i hi) (h₂ i hi)

theorem sameDefinedOn_iff_sameActualSupport {region : Set Nat} {left right : Point α} :
    SameDefinedOn region left right ↔ SameActualSupportOn region left right := by
  constructor
  · intro h
    ext i
    constructor
    · rintro ⟨hi, hl⟩
      exact ⟨hi, (h i hi).1 hl⟩
    · rintro ⟨hi, hr⟩
      exact ⟨hi, (h i hi).2 hr⟩
  · intro h i hi
    have e := Set.ext_iff.mp h i
    constructor
    · intro hl
      exact (e.mp ⟨hi, hl⟩).2
    · intro hr
      have hh : i ∈ ActualSupportOn region left := e.mpr ⟨hi, hr⟩
      exact hh.2

theorem refinesOnSameSupport_iff_subOn_sameActualSupport {region : Set Nat}
    {left right : Point α} :
    RefinesOnSameSupport region left right ↔
      SubOn region left right ∧ SameActualSupportOn region left right := by
  rw [refinesOnSameSupport_iff, sameDefinedOn_iff_sameActualSupport]

theorem agreeOn_iff_sameDefinedOn_onDefinedLeft {region : Set Nat} {left right : Point α} :
    AgreeOn region left right ↔
      SameDefinedOn region left right ∧ OnDefinedLeft region left right := by
  constructor
  · intro h
    exact ⟨fun i hi => by rw [h i hi], onDefinedLeft_of_agreeOn h⟩
  · rintro ⟨hs, hd⟩ i hi
    by_cases hleft : (left i).Nonempty
    · exact hd i hi hleft
    · have hright : ¬(right i).Nonempty := fun hr => hleft ((hs i hi).2 hr)
      exact Set.not_nonempty_iff_eq_empty.mp hleft ▸ Set.not_nonempty_iff_eq_empty.mp hright ▸ rfl

theorem onDefinedLeft_iff_overlapAgreesOn_actualSupportSubOn
    {region : Set Nat} {left right : Point α} :
    OnDefinedLeft region left right ↔
      OverlapAgreesOn region left right ∧ ActualSupportSubOn region left right := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi hl hr
      exact h i hi hl
    · intro i hi
      refine ⟨hi.1, ?_⟩
      obtain ⟨x, hx⟩ := hi.2
      exact ⟨_, by rw [← h i hi.1 hi.2]; exact hx⟩
  · rintro ⟨ho, hs⟩ i hi hl
    exact ho i hi hl ((hs ⟨hi, hl⟩).2)

theorem agreeOn_iff_sameDefinedOn_overlapAgreesOn {region : Set Nat}
    {left right : Point α} :
    AgreeOn region left right ↔
      SameDefinedOn region left right ∧ OverlapAgreesOn region left right := by
  constructor
  · intro h
    exact ⟨fun i hi => by rw [h i hi], overlapAgreesOn_of_agreeOn h⟩
  · rintro ⟨hs, ho⟩
    exact agreeOn_of_sameDefinedOn_overlap hs ho

theorem agreeOn_iff_sameDefinedOn_mutual_subOn {region : Set Nat}
    {left right : Point α} :
    AgreeOn region left right ↔
      SameDefinedOn region left right ∧ SubOn region left right ∧ SubOn region right left := by
  constructor
  · intro h
    exact ⟨fun i hi => by rw [h i hi], (agreeOn_iff_mutual_subOn.mp h).1,
      (agreeOn_iff_mutual_subOn.mp h).2⟩
  · rintro ⟨_, h₁, h₂⟩
    exact agreeOn_iff_mutual_subOn.mpr ⟨h₁, h₂⟩

theorem onDefinedLeft_iff_subOn_of_deterministic {region : Set Nat}
    {left right : Point α} (dr : Deterministic right) :
    OnDefinedLeft region left right ↔ SubOn region left right := by
  constructor
  · intro h i hi x hx
    exact (h i hi ⟨x, hx⟩) ▸ hx
  · intro h i hi hl
    obtain ⟨x, hx⟩ := hl
    apply Set.Subset.antisymm (h i hi)
    intro y hy
    exact (dr i (h i hi hx) hy).symm ▸ hx

theorem overlapAgreesOn_iff_subOn_of_actualSupportSubOn_of_deterministic
    {region : Set Nat} {left right : Point α} (dr : Deterministic right)
    (hs : ActualSupportSubOn region left right) :
    OverlapAgreesOn region left right ↔ SubOn region left right := by
  constructor
  · intro ho i hi x hx
    have hr : (right i).Nonempty := (hs ⟨hi, ⟨x, hx⟩⟩).2
    exact (ho i hi ⟨x, hx⟩ hr) ▸ hx
  · intro h i hi hl hr
    apply Set.Subset.antisymm (h i hi)
    intro y hy
    obtain ⟨x, hx⟩ := hl
    exact (dr i (h i hi hx) hy).symm ▸ hx

theorem refinesOnSameSupport_iff_agreeOn_of_deterministic
    {region : Set Nat} {left right : Point α}
    (_dl : Deterministic left) (dr : Deterministic right) :
    RefinesOnSameSupport region left right ↔ AgreeOn region left right := by
  constructor
  · rintro ⟨hsub, hs⟩
    apply agreeOn_of_refinesOnSameSupport ⟨hsub, hs⟩
    intro i hi y hy
    have hsupport : i ∈ ActualSupportOn region left := by
      rw [sameDefinedOn_iff_sameActualSupport.mp hs]
      exact ⟨hi, ⟨y, hy⟩⟩
    have hmem : (left i).Nonempty := hsupport.2
    obtain ⟨x, hx⟩ := hmem
    exact (dr i (hsub i hi hx) hy) ▸ hx
  · intro h
    exact ⟨(agreeOn_iff_mutual_subOn.mp h).1,
      fun i hi => by rw [h i hi]⟩

theorem sameActualSupportOn_of_sameDefinedOn {region : Set Nat} {left right : Point α}
    (h : SameDefinedOn region left right) : SameActualSupportOn region left right :=
  sameDefinedOn_iff_sameActualSupport.mp h

theorem subOn_union {a b : Set Nat} {left right : Point α} :
    SubOn (a ∪ b) left right ↔ SubOn a left right ∧ SubOn b left right := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨ha, hb⟩ i hi
    exact hi.elim (ha i) (hb i)

theorem sameDefinedOn_union {a b : Set Nat} {left right : Point α} :
    SameDefinedOn (a ∪ b) left right ↔ SameDefinedOn a left right ∧ SameDefinedOn b left right := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨ha, hb⟩ i hi
    exact hi.elim (ha i) (hb i)

theorem optionPoint_some_mem_iff {point : Point α} {i : Nat} {x : α} :
    some x ∈ optionPoint point i ↔ x ∈ point i := by
  classical
  by_cases h : (point i).Nonempty
  · simp [optionPoint, h]
  · have hxne : x ∉ point i := fun hx => h ⟨x, hx⟩
    simp [optionPoint, h, hxne]

theorem optionPoint_none_mem_iff {point : Point α} {i : Nat} :
    none ∈ optionPoint point i ↔ ¬(point i).Nonempty := by
  classical
  by_cases h : (point i).Nonempty
  · simp [optionPoint, h]
  · simp [optionPoint, h]

theorem sameDeclaredFootprint_not_sameActualSupport :
    ∃ (region : Set Nat) (left right : Point Bool),
      SameDeclaredFootprint region region ∧ ¬SameActualSupportOn region left right := by
  let region : Set Nat := {0}
  let left : Point Bool := empty
  let right : Point Bool := Silmaril.Cellwise.singleton 0 true
  refine ⟨region, left, right, rfl, ?_⟩
  intro h
  have h0 := Set.ext_iff.mp h 0
  simp [region, left, right, ActualSupportOn, support, Silmaril.Cellwise.singleton] at h0

theorem sameActualSupport_not_agree :
    ∃ (region : Set Nat) (left right : Point Bool),
      SameActualSupportOn region left right ∧ ¬AgreeOn region left right := by
  let region : Set Nat := {0}
  let left : Point Bool := Silmaril.Cellwise.singleton 0 true
  let right : Point Bool := Silmaril.Cellwise.singleton 0 false
  refine ⟨region, left, right, ?_, ?_⟩
  · ext i
    simp [region, left, right, ActualSupportOn, support, Silmaril.Cellwise.singleton]
  · intro h
    have h0 := h 0 (Set.mem_singleton 0)
    simp [left, right, Silmaril.Cellwise.singleton] at h0
theorem product_eq_without_agreement :
    ∃ (p r : Point Bool) (q : Point Unit),
      product p q = product r q ∧ ¬ AgreeOn ({0} : Set Nat) p r := by
  let p : Point Bool := Silmaril.Cellwise.singleton 0 true
  let r : Point Bool := empty
  let q : Point Unit := empty
  refine ⟨p, r, q, ?_, ?_⟩
  · funext i
    simp [p, r, q, product, Set.prod]
  · intro h
    have h0 := h 0 (Set.mem_singleton 0)
    simp [p, r, Silmaril.Cellwise.singleton] at h0

end Silmaril.Proofs.Prelude.Cellwise.Agreement
