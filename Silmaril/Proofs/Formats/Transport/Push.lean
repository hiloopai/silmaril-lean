module

public import Silmaril.Formats.Transport.Push.Defs
import Silmaril.Formats.Transport.Thms

public section

namespace Silmaril.Proofs.Formats.Transport.Push

open CategoryTheory
open Silmaril Silmaril.Formats Silmaril.Formats.Transport

variable {σ τ α β : Type}

theorem preserves_of_push {g : τ → Option σ} {E : EncRel τ α} {F : EncRel τ β} {f : α → β}
    (hE : ∀ t a, E t a → ∃ s, g t = some s)
    (hF : ∀ t t' b, F t b → (PER.ofDecoder g).rel t t' → F t' b)
    (h : EncRel.Preserves (E.pushPartial g) (F.pushPartial g) f) : EncRel.Preserves E F f := by
  intro t a hta
  obtain ⟨s, hs⟩ := hE t a hta
  obtain ⟨t', ht', hF'⟩ := h s a ⟨t, hs, hta⟩
  exact hF t' t (f a) hF' ⟨s, ht', hs⟩

theorem eq_of_push_eq {g : τ → Option σ} {E F : EncRel τ α}
    (hE : pushSupportedBy g ⟨α, E⟩) (hF : pushSupportedBy g ⟨α, F⟩)
    (h : E.pushPartial g = F.pushPartial g) : E = F := by
  have forward : ∀ {E F : EncRel τ α}, pushSupportedBy g ⟨α, E⟩ → pushSupportedBy g ⟨α, F⟩ →
      E.pushPartial g = F.pushPartial g → ∀ t a, E t a → F t a := fun hE hF h =>
    preserves_of_push (f := id) hE.1 hF.2 fun s a k => h ▸ k
  funext t a
  exact propext ⟨forward hE hF h t a, forward hF hE h.symm t a⟩

theorem per_pushPartial_iff {g : τ → Option σ} {X : EncCat τ} (hX : pushSupportedBy g X)
    {s s' : σ} :
    (X.rel.pushPartial g).per s s' ↔ ∃ t t', g t = some s ∧ g t' = some s' ∧ X.rel.per t t' := by
  constructor
  · intro h
    induction h with
    | single step =>
      obtain ⟨a, ⟨t, ht, h₁⟩, ⟨t', ht', h₂⟩⟩ := step
      exact ⟨t, t', ht, ht', .single ⟨a, h₁, h₂⟩⟩
    | tail _ step ih =>
      obtain ⟨t₀, t₁, h₀, h₁, chain⟩ := ih
      obtain ⟨a, ⟨t₁', h₁', k₁⟩, ⟨t₂, h₂, k₂⟩⟩ := step
      have back : X.rel t₁ a := hX.2 t₁' t₁ a k₁ ⟨_, h₁', h₁⟩
      exact ⟨t₀, t₂, h₀, h₂, .tail chain ⟨a, back, k₂⟩⟩
  · rintro ⟨t, t', ht, ht', h⟩
    induction h generalizing s' with
    | single step =>
      obtain ⟨a, k₁, k₂⟩ := step
      exact .single ⟨a, ⟨_, ht, k₁⟩, ⟨_, ht', k₂⟩⟩
    | tail _ step ih =>
      obtain ⟨a, k₁, k₂⟩ := step
      obtain ⟨sb, hb⟩ := hX.1 _ a k₁
      exact .tail (ih hb) ⟨a, ⟨_, hb, k₁⟩, ⟨_, ht', k₂⟩⟩

theorem pushSupportedBy_iff_of_injective {g : τ → Option σ}
    (inj : ∀ ⦃t t' s⦄, g t = some s → g t' = some s → t = t') (X : EncCat τ) :
    pushSupportedBy g X ↔ ∀ t a, X.rel t a → ∃ s, g t = some s :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ k ⟨_, ht, ht'⟩ => inj ht ht' ▸ k⟩⟩

theorem encode_injective {Outer Inner : Type} (c : Codec Outer Inner) ⦃a b : Inner⦄ ⦃s : Outer⦄
    (ha : c.encode a = some s) (hb : c.encode b = some s) : a = b :=
  Option.some.inj ((c.decode_encode ha).symm.trans (c.decode_encode hb))

end Silmaril.Proofs.Formats.Transport.Push
