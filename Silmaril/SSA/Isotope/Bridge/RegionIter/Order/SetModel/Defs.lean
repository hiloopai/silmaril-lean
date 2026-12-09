module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.SetModel.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Defs

/-! # Two native one-exit regions over the coin signature

`exitInl = br 0 (inl ())` exits deterministically with the left tag, while
`exitFlip = br 0 (flip ())` exits with a nondeterministically chosen tag. Both
have the single exit type `unit + unit`.
-/

@[expose] public section

namespace Silmaril.Isotope.Morphism.SSAIter.SetModel

open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)

/-- The single exit type `unit + unit`. -/
abbrev exits : Fin 1 → Ty Empty := fun _ => Silmaril.coprod Silmaril.unit Silmaril.unit

/-- Exit `0` with `inl ()`. -/
def exitInl : LambdaSSA.Region Coin := .br 0 (.inl .unit)

/-- Exit `0` with the result of `flip ()`. -/
def exitFlip : LambdaSSA.Region Coin := .br 0 (.op .flip .unit)

end Silmaril.Isotope.Morphism.SSAIter.SetModel
