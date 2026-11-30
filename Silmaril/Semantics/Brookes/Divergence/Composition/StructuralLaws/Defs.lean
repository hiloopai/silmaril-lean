module

public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Mathlib.Logic.Equiv.Defs

/-! # Scheduler isomorphisms and bounded return continuations -/

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}

/-- The same step graph under a bijection of controls, with a map on returns.
The step equivalence preserves the whole label, including visible identities. -/
structure Machine.ControlIso (p : Machine Store X A) (q : Machine Store Y B)
    (control : X ≃ Y) (result : A → B) : Prop where
  steps : ∀ x x' label, p.Steps x label x' ↔ q.Steps (control x) label (control x')
  returns : ∀ x b, q.inspect (control x) = .inl b ↔
    ∃ a, p.inspect x = .inl a ∧ result a = b

/-- A deterministic, store-preserving return tail of exactly the stated
length. Its inspect equations rule out visible, branching and stuck control. -/
inductive Machine.SilentReturn (p : Machine Store X A) : X → Nat → A → Prop where
  | done {x a} (h : p.inspect x = .inl a) : SilentReturn p x 0 a
  | step {x x' n a} (h : p.inspect x = .inr (Round.pure x'))
      (tail : SilentReturn p x' n a) : SilentReturn p x (n + 1) a

end Silmaril.Semantics.Brookes.Divergence
