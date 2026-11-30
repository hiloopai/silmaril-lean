module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Dispatcher
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.Thms
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Regression

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Regression

open Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression
open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)

def seed : HasType Instr Γ β load word := .op .unit

def stateMap : HasType Instr Γ (.snoc β word) (.bv 0) word := .bv

def castUnit : HasType Instr Γ (.snoc β word) .unit Silmaril.unit :=
  .sub .unit (.refl Silmaril.unit)

def body : HasType Instr Γ (.snoc β word) (.inl .unit) (coprod Silmaril.unit word) :=
  .inl castUnit

def square : Deriv (⊥ : Bool) Γ (.case body (.inl HasType.newest) (.inr stateMap.underBinder))
    (body.underBinder.instantiate stateMap) :=
  .trans (.caseBetaL castUnit (.inl HasType.newest) (.inr stateMap.underBinder))
    (.letBeta .unit castUnit (.inl HasType.newest))

/-- The assembly obtains uniformity's square comparison by recurring through
the actual case beta and let beta witness at a body containing a cast. -/
theorem uniformity_with_square :
    Compares (.iterUniformity seed stateMap .bv body body square) :=
  compares _

/-- The real dispatcher consumes the assembled native field at an imported
exact witness with an effectful load. -/
theorem canonical_native_eta :
    LoweringCongruent (LetParIter.derivation exactLet) (LetParIter.derivation exactLoad) :=
  GeneratedSpecialization.lower_sound dispatcherRemainder imported_eta

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Regression
