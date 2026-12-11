module

public import Silmaril.Logic.Lem.Indreln.Defs
public import Mathlib.Order.ScottContinuity

public section

namespace Silmaril.Logic.Lem.Indreln.Proofs

open Core

variable {T : TypeModel} {n m d : Nat} {F : Fragment} {σ : Signature n m} {Γ : Ctx n d}
  (M : Model F) (δ : TyEnv n)

theorem mono (p : Premise F σ Γ) (ρ : Env δ Γ) :
    Monotone (fun X => p.holds M δ X ρ) := by
  induction p with
  | test _ => exact fun _ _ _ ht => ht
  | call a => exact fun _ _ h ha => h a.rel ha
  | both _ _ hl hr => exact fun _ _ h hp => ⟨hl h hp.1, hr h hp.2⟩
  | either _ _ hl hr => exact fun _ _ h hp => hp.imp (hl h) (hr h)

theorem consequences_mono :
    Monotone (fun z : Set (Rule F σ) × Relations T σ δ => consequences M δ z.1 z.2) := by
  rintro _ _ h i xs ⟨r, hr, ρ, hp, he⟩
  exact ⟨r, h.1 hr, ρ, mono M δ r.premise ρ h.2 hp, he⟩

theorem prefixed_iff (rs : Set (Rule F σ)) (X : Relations T σ δ) :
    consequences M δ rs X ≤ X ↔ ∀ r ∈ rs, r.closed M δ X := by
  constructor
  · exact fun h r hr ρ hp => h _ ⟨r, hr, ρ, hp, rfl⟩
  · rintro h i xs ⟨r, hr, ρ, hp, he⟩
    have hf := h r hr ρ hp
    rw [he] at hf
    exact hf

/-- A finite positive premise true at a directed limit already holds at
some stage. Conjunction is the only case that needs a common upper stage. -/
private theorem witness {s : Set (Set (Rule F σ) × Relations T σ δ)}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {X : Relations T σ δ}
    (hlub : IsLUB (Prod.snd '' s) X) (p : Premise F σ Γ) (ρ : Env δ Γ)
    (hp : p.holds M δ X ρ) : ∃ z ∈ s, p.holds M δ z.2 ρ := by
  induction p with
  | test _ =>
      obtain ⟨z, hz⟩ := hne
      exact ⟨z, hz, hp⟩
  | call a =>
      have h : X ≤ fun i => {xs | ∃ z ∈ s, xs ∈ z.2 i} := hlub.2 (by
        rintro _ ⟨z, hz, rfl⟩ i xs hx
        exact ⟨z, hz, hx⟩)
      exact h a.rel hp
  | both l r hl hr =>
      obtain ⟨u, hu, hpu⟩ := hl hp.1
      obtain ⟨v, hv, hpv⟩ := hr hp.2
      obtain ⟨w, hw, huw, hvw⟩ := hdir u hu v hv
      exact ⟨w, hw, mono M δ l ρ huw.2 hpu, mono M δ r ρ hvw.2 hpv⟩
  | either _ _ hl hr =>
      rcases hp with h | h
      · obtain ⟨u, hu, hpu⟩ := hl h
        exact ⟨u, hu, .inl hpu⟩
      · obtain ⟨v, hv, hpv⟩ := hr h
        exact ⟨v, hv, .inr hpv⟩

theorem continuous :
    ScottContinuous (fun z : Set (Rule F σ) × Relations T σ δ => consequences M δ z.1 z.2) := by
  intro s hne hdir z hz
  obtain ⟨hrules, hrels⟩ := isLUB_prod.mp hz
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    exact consequences_mono M δ (hz.1 hu)
  · rintro Y hY i xs ⟨r, hr, ρ, hp, he⟩
    have h : z.1 ⊆ {r | ∃ u ∈ s, r ∈ u.1} := hrules.2 (by
      rintro _ ⟨u, hu, rfl⟩ t ht
      exact ⟨u, hu, ht⟩)
    obtain ⟨u, hu, hru⟩ := h hr
    obtain ⟨v, hv, hpv⟩ := witness M δ hne hdir hrels _ ρ hp
    obtain ⟨w, hw, huw, hvw⟩ := hdir u hu v hv
    exact hY ⟨w, hw, rfl⟩ i ⟨r, huw.1 hru, ρ, mono M δ _ ρ hvw.2 hpv, he⟩

end Silmaril.Logic.Lem.Indreln.Proofs
