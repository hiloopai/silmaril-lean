module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Defs
public import Silmaril.Raw.SSA.Isotope.Morphism.CaseIter

/-! # One-step squares of loop bodies

For a loop-free body `b` over state `A`, a loop-free dispatcher `d` over a
state `X`, and a state map `h : A → X`, the two sides of the uniformity
square are:

- `stepL b h = case b (inl y ↦ inl y) (inr s ↦ inr h(s))`: one step of `b`,
  then the state map;
- `stepR d h = d[h]`: the state map, then one step of `d`.

Both are LetCase terms (no iteration), so their observations are those of a
single loop step.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {Φ : Type} {n : Nat}

/-- One step of `b`, then the state map `h`. -/
def stepL (b h : LetCase.LocallyNameless.Tm Empty Φ (n + 1)) : LetCase.LocallyNameless.Tm Empty Φ (n + 1) :=
  .case b (.inl (.bv 0)) (.inr (LetCase.LocallyNameless.Tm.underBinder h))

/-- The state map `h`, then one step of `d`. -/
def stepR (d h : LetCase.LocallyNameless.Tm Empty Φ (n + 1)) : LetCase.LocallyNameless.Tm Empty Φ (n + 1) :=
  LetCase.LocallyNameless.Tm.instantiate (LetCase.LocallyNameless.Tm.underBinder d) h

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
