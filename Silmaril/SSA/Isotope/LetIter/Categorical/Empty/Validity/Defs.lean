module

public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Defs

/-! # Intrinsically typed empty-scrutinee witnesses -/

@[expose] public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.AbortCounterexample

open Silmaril.Isotope.LetIter.LocallyNameless (Derivation)
open Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic (Term)

local instance : HasTy Bool (Ty Empty) := signature.hasTy
local instance : HasEff Bool Bool := signature.hasEff
local instance : EffectIteration Bool := EffectIteration.complete Bool

/-- Exact typing derivation for the direct endpoint. -/
def directAbortDerivation :
    Derivation Bool (Ctx.nil : Ctx Empty (Ty Empty)) .nil (.abort (.op true .unit)) Ty.unit :=
  .abort (.op .unit)

/-- Exact typing derivation for the sequenced endpoint. -/
def sequencedAbortDerivation :
    Derivation Bool (Ctx.nil : Ctx Empty (Ty Empty)) .nil (.let₁ (.op true .unit) (.abort (.bv 0))) Ty.unit :=
  .let₁ (.op .unit) (.abort .bv)

/-- Abort the effectful empty scrutinee directly. -/
def directAbort : Term Bool (Ctx.nil : Ctx Empty (Ty Empty)) .nil Ty.unit true :=
  ⟨_, directAbortDerivation.toHasType.hasTypeEffect_top⟩

/-- Bind the effectful empty scrutinee and abort on the bound variable. -/
def sequencedAbort : Term Bool (Ctx.nil : Ctx Empty (Ty Empty)) .nil Ty.unit true :=
  ⟨_, sequencedAbortDerivation.toHasType.hasTypeEffect_top⟩

end Silmaril.Isotope.LetIter.Semantics.Categorical.AbortCounterexample
