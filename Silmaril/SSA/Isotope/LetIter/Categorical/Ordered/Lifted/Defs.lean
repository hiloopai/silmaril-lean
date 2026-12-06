module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Defs

/-! # Kleisli tagged traces under a lifted outcome order

`TraceModel` orders tagged traces by inclusion of outcome sets. Here the
outcomes themselves carry an order (`TraceOrder W T`): a preorder `wle` on
logs, compatible with concatenation, and a preorder `tle` on pending tags.

An outcome is below another (`OutLe`) when:
- both return the **same** value, or both stop at pending tags related by
  `tle`;
- and their logs are related by `wle`.

A computation is below another (`HLe`) when each of its outcomes is below
some outcome of the other: the lower (Hoare) lifting of `OutLe`. Arrows of
`KT W T` are ordered pointwise (`liftedOrder`).

With `wle` and `tle` the equalities this is `TraceModel.traceHomPreorder`.
With a log order that relates exchanges of related request labels, a request
of a lower label is below a request of a higher one at the same operand.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.Lifted

open CategoryTheory
open Silmaril.Semantics.NondeterministicTrace
open TraceModel (KT)

/-- **A preorder on logs and pending tags**, with concatenation monotone. -/
structure TraceOrder (W T : Type) [Monoid W] where
  wle : W → W → Prop
  tle : T → T → Prop
  wle_refl : ∀ w, wle w w
  wle_trans : ∀ {u v w}, wle u v → wle v w → wle u w
  tle_refl : ∀ t, tle t t
  tle_trans : ∀ {s t u}, tle s t → tle t u → tle s u
  wle_mul : ∀ {u u' v v'}, wle u u' → wle v v' → wle (u * v) (u' * v')

variable {W T : Type} [Monoid W]

/-- Results are related when equal values, or related pending tags. -/
def ResLe (O : TraceOrder W T) {A : Type} : Except T A → Except T A → Prop
  | .ok a, .ok a' => a = a'
  | .error t, .error t' => O.tle t t'
  | _, _ => False

/-- **The outcome order.** -/
def OutLe (O : TraceOrder W T) {A : Type} (o o' : Except T A × W) : Prop :=
  ResLe O o.1 o'.1 ∧ O.wle o.2 o'.2

/-- **The lower lifting**: each outcome is below some outcome of the other. -/
def HLe (O : TraceOrder W T) {A : Type} (p p' : Tagged W T A) : Prop :=
  ∀ o ∈ p.outcomes, ∃ o' ∈ p'.outcomes, OutLe O o o'

theorem OutLe.refl (O : TraceOrder W T) {A : Type} (o : Except T A × W) : OutLe O o o := by
  obtain ⟨r, w⟩ := o
  cases r <;> exact ⟨by simp [ResLe, O.tle_refl], O.wle_refl w⟩

theorem OutLe.trans (O : TraceOrder W T) {A : Type} {o₁ o₂ o₃ : Except T A × W} (h₁ : OutLe O o₁ o₂)
    (h₂ : OutLe O o₂ o₃) : OutLe O o₁ o₃ := by
  refine ⟨?_, O.wle_trans h₁.2 h₂.2⟩
  obtain ⟨a, u⟩ := o₁
  obtain ⟨b, v⟩ := o₂
  obtain ⟨c, x⟩ := o₃
  have r₁ := h₁.1
  have r₂ := h₂.1
  cases a <;> cases b <;> cases c <;> simp_all [ResLe]
  exact O.tle_trans r₁ r₂

/-- **The pointwise lifted hom order** on `KT W T`. -/
@[instance_reducible] def liftedOrder (O : TraceOrder W T) : ∀ X Y : KT W T, Preorder (X ⟶ Y) := fun _ _ =>
  { le := fun f g => ∀ x, HLe O (f.of x) (g.of x)
    lt := fun f g => (∀ x, HLe O (f.of x) (g.of x)) ∧ ¬ ∀ x, HLe O (g.of x) (f.of x)
    le_refl := fun _ _ o ho => ⟨o, ho, OutLe.refl O o⟩
    le_trans := fun _ _ _ hfg hgh x o ho => by
      obtain ⟨o₁, h₁, e₁⟩ := hfg x o ho
      obtain ⟨o₂, h₂, e₂⟩ := hgh x o₁ h₁
      exact ⟨o₂, h₂, OutLe.trans O e₁ e₂⟩
    lt_iff_le_not_ge := fun _ _ => Iff.rfl }

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.Lifted
