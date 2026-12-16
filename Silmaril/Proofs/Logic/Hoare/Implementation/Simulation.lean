module

public import Silmaril.Logic.Hoare.Implementation.Defs

public section

namespace Silmaril.Logic.Hoare.Implementation.Proofs

open Typed Fragment Silmaril.Logic.Hoare.Function
open Function.Representation (exits)

variable {A B X Y U V : Type*} {R : Representation A B X Y} {S : Representation X Y U V}
  {s : A → Behavior B} {t : X → Behavior Y} {r : U → Behavior V}

theorem map_all (h : Simulation R s t) (f n : Prop) (p : A → Prop) (q : A → B → Prop)
    (v : ∀ a, p a → (s a).all f n (q a)) :
    ∀ x, R.lowerPre p x → (t x).all f n (R.lowerPost p q x) := by
  apply (R.all_lower_iff t p q f n).mpr
  intro a ha x e z hz
  cases z with
  | none => exact v a ha _ (h.nonprogress e hz)
  | some out =>
    cases out with
    | trap => exact v a ha _ (h.fault e hz)
    | returned y =>
      obtain ⟨d, all⟩ := h.returns e hz
      exact ⟨d, fun b hb => v a ha _ (all b hb)⟩

theorem simulation_iff :
    Simulation R s t ↔ (∀ a, R.encodable a) ∧
      ∀ (f n : Prop) (p : A → Prop) (q : A → B → Prop),
        (∀ a, p a → (s a).all f n (q a)) →
        ∀ x, R.lowerPre p x → (t x).all f n (R.lowerPost p q x) := by
  refine ⟨fun h => ⟨h.input, map_all h⟩, ?_⟩
  rintro ⟨cover, map⟩
  have test (a : A) (x : X) (e : R.entry a x) :
      (t x).all (some .trap ∈ (s a).val.run) (none ∈ (s a).val.run) (R.accepts a (exits s a) x) := by
    have self : (s a).all (some .trap ∈ (s a).val.run) (none ∈ (s a).val.run) (exits s a) := by
      rintro (_ | (_ | _)) hz <;> exact hz
    have k := map (some .trap ∈ (s a).val.run) (none ∈ (s a).val.run)
      (fun b => b = a) (exits s) (by rintro _ rfl; exact self)
    exact (R.all_lower_iff t _ _ _ _).mp k a rfl x e
  exact ⟨cover, fun e hy => test _ _ e _ hy, fun e hf => test _ _ e _ hf, fun e hn => test _ _ e _ hn⟩

theorem comp (h : Simulation R s t) (k : Simulation S t r) : Simulation (chain R S) s r := by
  constructor
  · intro a
    obtain ⟨x, e⟩ := h.input a
    obtain ⟨u, e'⟩ := k.input x
    exact ⟨u, x, e, e'⟩
  · rintro a u v ⟨x, e, e'⟩ hv
    obtain ⟨⟨y, dy⟩, hy⟩ := k.returns e' hv
    obtain ⟨b, db⟩ := (h.returns e (hy y dy)).1
    refine ⟨⟨b, x, y, e, e', dy, db⟩, ?_⟩
    rintro b' ⟨x', y', e₁, e₂, d₂, d₁⟩
    exact (h.returns e₁ ((k.returns e₂ hv).2 y' d₂)).2 b' d₁
  · rintro a u ⟨x, e, e'⟩ hf
    exact h.fault e (k.fault e' hf)
  · rintro a u ⟨x, e, e'⟩ hn
    exact h.nonprogress e (k.nonprogress e' hn)

theorem chain_post (h : Simulation R s t) (k : Simulation S t r)
    (p : A → Prop) (q : A → B → Prop) {u : U} {v : V} (hv : exits r u v) :
    (chain R S).lowerPost p q u v ↔ S.lowerPost (R.lowerPre p) (R.lowerPost p q) u v := by
  constructor
  · intro all x e' _
    obtain ⟨d, hy⟩ := k.returns e' hv
    refine ⟨d, fun y dy a e ha => ⟨(h.returns e (hy y dy)).1, ?_⟩⟩
    exact fun b db => (all a ⟨x, e, e'⟩ ha).2 b ⟨x, y, e, e', dy, db⟩
  · intro all a e ha
    refine ⟨((comp h k).returns e hv).1, ?_⟩
    rintro b ⟨x, y, e₁, e₂, dy, db⟩
    exact ((all x e₂ ⟨a, e₁, ha⟩).2 y dy a e₁ ha).2 b db

theorem chain_assoc {Z W : Type*} (R : Representation A B X Y) (S : Representation X Y U V)
    (T : Representation U V Z W) : chain (chain R S) T = chain R (chain S T) := by
  apply congrArg₂ Representation.mk
  · funext a z
    exact propext ⟨fun ⟨u, ⟨x, e₁, e₂⟩, e₃⟩ => ⟨x, e₁, u, e₂, e₃⟩,
      fun ⟨x, e₁, u, e₂, e₃⟩ => ⟨u, ⟨x, e₁, e₂⟩, e₃⟩⟩
  · funext a z w b
    apply propext
    constructor
    · rintro ⟨u, v, _, e₃, d₃, x, y, e₁, e₂, d₂, d₁⟩
      exact ⟨x, y, e₁, ⟨u, e₂, e₃⟩, ⟨u, v, e₂, e₃, d₃, d₂⟩, d₁⟩
    · rintro ⟨x, y, e₁, _, ⟨u, v, e₂, e₃, d₃, d₂⟩, d₁⟩
      exact ⟨u, v, ⟨x, e₁, e₂⟩, e₃, d₃, x, y, e₁, e₂, d₂, d₁⟩

end Silmaril.Logic.Hoare.Implementation.Proofs
