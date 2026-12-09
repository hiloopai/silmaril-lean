module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Example.Defs

/-! # A closed coin axiom over one bound variable

`flipAt` is the single closed instance `inl y ⊑ flip y` over one bound
`y : unit`. It is not closed under substitution, so it is used through its
substitution closure.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenCompletenessExample

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)
open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

/-- The single closed instance `y : unit ⊢ inl y ⊑ flip y`. -/
inductive FlipAt : TypedRelation Empty Coin (Ty Empty) where
  | mk : FlipAt (.snoc .nil Silmaril.unit) (.inl (.bv 0)) (.op .flip (.bv 0)) C2

end Silmaril.Isotope.LetCase.Syntactic.OpenCompletenessExample
