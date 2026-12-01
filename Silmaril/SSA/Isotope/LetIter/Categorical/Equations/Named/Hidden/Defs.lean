module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Named.Visible.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Defs

/-! # A hidden slot of empty type

The free context has one anonymous slot of type `empty` and no names. The
signature is the two effectful Unit-to-empty instructions of the existing
abort counterexample, and the purity test is `false`. The endpoints are the
two injections of `()` into `unit + unit`, at effect bound `false`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.Hidden

open Silmaril.Isotope.LetIter.Semantics.Categorical.AbortCounterexample (signature)

local instance : HasTy Bool (Ty Empty) := signature.hasTy
local instance : HasEff Bool Bool := signature.hasEff
local instance : EffectIteration Bool := EffectIteration.complete Bool

/-- One anonymous slot of empty type. -/
abbrev hiddenCtx : Ctx Empty (Ty Empty) := .snoc .nil none .empty

/-- `unit + unit`. -/
abbrev bool : Ty Empty := .coprod .unit .unit

/-- `inl ()` in the hidden context. -/
def left : Term Bool hiddenCtx .nil bool false :=
  ⟨.inl .unit, .inl .unit, bot_le⟩

/-- `inr ()` in the hidden context. -/
def right : Term Bool hiddenCtx .nil bool false :=
  ⟨.inr .unit, .inr .unit, bot_le⟩

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations.Named.Hidden
