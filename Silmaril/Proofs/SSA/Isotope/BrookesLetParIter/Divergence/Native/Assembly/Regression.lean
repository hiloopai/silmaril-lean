module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Dispatcher
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.Thms
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.ComparisonRegression

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Regression

open Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression
open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open Silmaril.Semantics.Brookes.Divergence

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

def loopTyping : LetIter.LocallyNameless.Derivation Instr Γ β
    (.iter .unit (.inr .unit)) Silmaril.empty :=
  .iter .unit (.inr .unit)

def boundLoopTyping : LetIter.LocallyNameless.Derivation Instr Γ β
    (.let₁ .unit (.iter (.bv 0) (.inr .unit))) Silmaril.empty :=
  .let₁ .unit (.iter .bv (.inr .unit))

theorem imported_iterBind : LetParIter.Equiv (⊥ : Bool) Γ
    (LetParIter.derivation loopTyping) (LetParIter.derivation boundLoopTyping) :=
  .native loopTyping boundLoopTyping ⟨.iterBind .unit (.inr .unit)⟩

def canonicalLoop := lower (LetParIter.derivation loopTyping) PUnit.unit PUnit.unit

def canonicalBoundLoop := lower (LetParIter.derivation boundLoopTyping) PUnit.unit PUnit.unit

/-- The canonical dispatcher takes an actual native iteration-bind witness
and preserves a concrete infinite silent run with empty visible word. -/
theorem canonical_iterBind_silent (s : Store) :
    canonicalLoop.machine.SilentDivergence canonicalLoop.entry s [] ∧
      canonicalBoundLoop.machine.SilentDivergence canonicalBoundLoop.entry s [] := by
  have silent : canonicalLoop.machine.SilentDivergence canonicalLoop.entry s [] := by
    have endpoint : silentLoop = canonicalLoop := lowerNative_nativeTyping loopTyping _ _
    rw [← endpoint]
    exact (mutual_observations (equivalent_letEta loop PUnit.unit PUnit.unit)).1.2.2
      s [] (eta_preserves_silent s)
  exact ⟨silent, (GeneratedSpecialization.observations dispatcherRemainder imported_iterBind
    PUnit.unit PUnit.unit).1.2.2 s [] silent⟩

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Regression
