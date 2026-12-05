module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Defs

/-! # Closed valuations of an enumeration context

`valSubst β ρ` substitutes, for every bound variable `i` of `β`, the closed
constructor term of the value `ρ i`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- The closed substitution of a valuation. -/
def valSubst {n : Nat} (β : BoundCtx (Ty α) n)
    (ρ : (i : Fin n) → LetCase.Structural.Finite.Stop.PureAtom.CVal α Φ (β.get i)) : Fin n → ITm Empty Φ 0 :=
  fun i => Morphism.CaseIter.embed (valTm (β.get i) (ρ i))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
