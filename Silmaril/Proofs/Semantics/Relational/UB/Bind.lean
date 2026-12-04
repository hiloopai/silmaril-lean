module

public import Silmaril.Semantics.Relational.UB.Bind.Defs
public import Silmaril.Semantics.Relational.UB.Thms

public section

namespace Silmaril.Proofs.Relational.UB

open Silmaril.Relational.UB

variable {α β γ Reason : Type*}

namespace Catastrophic

open Silmaril.Relational.UB.Catastrophic

theorem forget_coe (s : Set α) : forget (s : Catastrophic α) = s := rfl

theorem ext_iff' {x y : Catastrophic α} :
    x = y ↔ (x = ⊤ ↔ y = ⊤) ∧ x.forget = y.forget := by
  refine ⟨fun h => h ▸ ⟨Iff.rfl, rfl⟩, fun ⟨top, fg⟩ => ?_⟩
  cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe
  · rfl
  · exact absurd (top.mp rfl) WithTop.coe_ne_top
  · exact absurd (top.mpr rfl) WithTop.coe_ne_top
  · exact congrArg _ fg

theorem bind_coe_of_top {s : Set α} {k : α → Catastrophic β} (h : ∃ a ∈ s, k a = ⊤) :
    bind (s : Catastrophic α) k = ⊤ := by
  simp [Silmaril.Relational.UB.Catastrophic.bind, h]

theorem bind_coe_of_ne_top {s : Set α} {k : α → Catastrophic β} (h : ∀ a ∈ s, k a ≠ ⊤) :
    bind (s : Catastrophic α) k = defined (⋃ a ∈ s, (k a).forget) := by
  have : ¬ ∃ a ∈ s, k a = ⊤ := fun ⟨a, ha, e⟩ => h a ha e
  simp only [Silmaril.Relational.UB.Catastrophic.bind, this]
  rfl

theorem bind_eq_top_iff (x : Catastrophic α) (k : α → Catastrophic β) :
    bind x k = ⊤ ↔ x = ⊤ ∨ ∃ a ∈ x.forget, k a = ⊤ := by
  cases x using WithTop.recTopCoe with
  | top => exact iff_of_true rfl (Or.inl rfl)
  | coe s =>
    by_cases h : ∃ a ∈ s, k a = ⊤
    · exact iff_of_true (bind_coe_of_top h) (Or.inr h)
    · rw [bind_coe_of_ne_top fun a ha e => h ⟨a, ha, e⟩]
      exact iff_of_false WithTop.coe_ne_top (by rintro (e | e) <;> [exact WithTop.coe_ne_top e; exact h e])

theorem forget_bind_of_ne_top {x : Catastrophic α} {k : α → Catastrophic β}
    (h : bind x k ≠ ⊤) : (bind x k).forget = ⋃ a ∈ x.forget, (k a).forget := by
  have h' := mt (bind_eq_top_iff x k).mpr h
  push Not at h'
  cases x using WithTop.recTopCoe with
  | top => exact absurd rfl h'.1
  | coe s => rw [bind_coe_of_ne_top (s := s) h'.2]; rfl

theorem defined_forget {x : Catastrophic α} (h : x ≠ ⊤) : defined x.forget = x := by
  cases x using WithTop.recTopCoe with
  | top => exact absurd rfl h
  | coe s => rfl

theorem pure_bind (a : α) (k : α → Catastrophic β) : bind (pure a) k = k a := by
  by_cases h : k a = ⊤
  · rw [h]; exact bind_coe_of_top ⟨a, rfl, h⟩
  · change bind ((({a} : Set α)) : Catastrophic α) k = k a
    rw [bind_coe_of_ne_top (by simpa using h), Set.biUnion_singleton]
    exact defined_forget h

theorem bind_pure (x : Catastrophic α) : bind x pure = x := by
  cases x using WithTop.recTopCoe with
  | top => rfl
  | coe s =>
    rw [bind_coe_of_ne_top (k := pure) fun _ _ => WithTop.coe_ne_top]
    exact congrArg _ (Set.biUnion_of_singleton s)

theorem bind_assoc (x : Catastrophic α) (f : α → Catastrophic β) (g : β → Catastrophic γ) :
    bind (bind x f) g = bind x (fun a => bind (f a) g) := by
  cases x using WithTop.recTopCoe with
  | top => rfl
  | coe s =>
    by_cases h1 : ∃ a ∈ s, f a = ⊤
    · obtain ⟨a, ha, e⟩ := h1
      rw [bind_coe_of_top ⟨a, ha, e⟩, bind_coe_of_top ⟨a, ha, by rw [e]; rfl⟩]
      rfl
    · push Not at h1
      rw [bind_coe_of_ne_top h1]
      by_cases h2 : ∃ b ∈ ⋃ a ∈ s, (f a).forget, g b = ⊤
      · obtain ⟨b, hb, e⟩ := h2
        simp only [Set.mem_iUnion] at hb
        obtain ⟨a, ha, hb⟩ := hb
        rw [defined, bind_coe_of_top ⟨b, Set.mem_biUnion ha hb, e⟩]
        refine (bind_coe_of_top ⟨a, ha, ?_⟩).symm
        rw [← defined_forget (h1 a ha)]
        exact bind_coe_of_top ⟨b, hb, e⟩
      · push Not at h2
        have inner : ∀ a ∈ s, bind (f a) g = defined (⋃ b ∈ (f a).forget, (g b).forget) :=
          fun a ha => by
            rw [← defined_forget (h1 a ha), defined, bind_coe_of_ne_top]
            · rfl
            · exact fun b hb => h2 b (Set.mem_biUnion ha hb)
        rw [defined, bind_coe_of_ne_top h2, bind_coe_of_ne_top fun a ha => by
          rw [inner a ha]; exact WithTop.coe_ne_top]
        refine congrArg _ (Set.ext fun c => ?_)
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩
          exact ⟨a, ha, by rw [inner a ha]; exact Set.mem_biUnion hb hc⟩
        · rintro ⟨a, ha, hc⟩
          rw [inner a ha] at hc
          simp only [defined, forget_coe, Set.mem_iUnion] at hc
          obtain ⟨b, hb, hc⟩ := hc
          exact ⟨b, ⟨a, ha, hb⟩, hc⟩

theorem bind_mono {x y : Catastrophic α} {k l : α → Catastrophic β} (hxy : x ≤ y)
    (hkl : ∀ a, k a ≤ l a) : bind x k ≤ bind y l := by
  cases y using WithTop.recTopCoe with
  | top => exact le_top
  | coe t =>
    cases x using WithTop.recTopCoe with
    | top => exact absurd (top_unique hxy) WithTop.coe_ne_top
    | coe s =>
      have hst : s ⊆ t := WithTop.coe_le_coe.mp hxy
      by_cases h : ∃ a ∈ t, l a = ⊤
      · rw [bind_coe_of_top h]; exact le_top
      · push Not at h
        have hk : ∀ a ∈ s, k a ≠ ⊤ := fun a ha e =>
          h a (hst ha) (top_unique (e ▸ hkl a))
        rw [bind_coe_of_ne_top hk, bind_coe_of_ne_top h]
        refine WithTop.coe_le_coe.mpr fun c hc => ?_
        simp only [Set.mem_iUnion] at hc ⊢
        obtain ⟨a, ha, hc⟩ := hc
        have := hkl a
        rw [← defined_forget (hk a ha), ← defined_forget (h a (hst ha))] at this
        exact ⟨a, hst ha, WithTop.coe_le_coe.mp this hc⟩

theorem bind_defined_defined (s : Set α) (f : α → Set β) :
    bind (defined s) (fun a => defined (f a)) = defined (⋃ a ∈ s, f a) := by
  rw [defined, bind_coe_of_ne_top (k := fun a => defined (f a)) fun _ _ => WithTop.coe_ne_top]
  rfl

theorem bind_congr {s : Set α} {k l : α → Catastrophic β} (h : ∀ a ∈ s, k a = l a) :
    bind (defined s) k = bind (defined s) l := by
  by_cases t : ∃ a ∈ s, k a = ⊤
  · obtain ⟨a, ha, e⟩ := t
    rw [defined, bind_coe_of_top ⟨a, ha, e⟩, bind_coe_of_top ⟨a, ha, h a ha ▸ e⟩]
  · push Not at t
    rw [defined, bind_coe_of_ne_top t, bind_coe_of_ne_top fun a ha => h a ha ▸ t a ha]
    exact congrArg _ (Set.iUnion₂_congr fun a ha => by rw [h a ha])

end Catastrophic

namespace Explicit

open Silmaril.Relational.UB.Explicit

theorem collapse_bind (x : Explicit α Reason) (k : α → Explicit β Reason) :
    (x.bind k).collapse = Catastrophic.bind x.collapse (fun a => (k a).collapse) := by
  by_cases hx : x.Safe
  · rw [collapse_of_safe hx]
    by_cases hk : ∃ a ∈ x.results, ¬ (k a).Safe
    · obtain ⟨a, ha, hu⟩ := hk
      rw [collapse_of_unsafe, Catastrophic.defined, Catastrophic.bind_coe_of_top ⟨a, ha, collapse_of_unsafe hu⟩]
      intro hs
      exact hu (Set.eq_empty_iff_forall_notMem.mpr fun r hr =>
        (Set.eq_empty_iff_forall_notMem.mp hs) r (Or.inr (Set.mem_biUnion ha hr)))
    · push Not at hk
      have safe : (x.bind k).Safe := by
        show x.reasons ∪ ⋃ a ∈ x.results, (k a).reasons = ∅
        rw [hx, Set.empty_union]
        refine Set.eq_empty_iff_forall_notMem.mpr fun r hr => ?_
        simp only [Set.mem_iUnion] at hr
        obtain ⟨a, ha, hr⟩ := hr
        rw [show (k a).reasons = ∅ from hk a ha] at hr
        exact hr
      simp only [collapse_of_safe safe, Catastrophic.defined]
      rw [Catastrophic.bind_coe_of_ne_top fun a ha => by
        rw [collapse_of_safe (hk a ha)]; exact WithTop.coe_ne_top]
      refine congrArg _ (Set.ext fun c => ?_)
      change c ∈ ⋃ a ∈ x.results, (k a).results ↔ _
      simp only [Set.mem_iUnion]
      refine exists_congr fun a => exists_congr fun ha => ?_
      rw [collapse_of_safe (hk a ha)]; rfl
  · rw [collapse_of_unsafe hx, collapse_of_unsafe]
    · rfl
    · intro hs
      exact hx (Set.eq_empty_iff_forall_notMem.mpr fun r hr =>
        (Set.eq_empty_iff_forall_notMem.mp hs) r (Or.inl hr))

end Explicit

end Silmaril.Proofs.Relational.UB
