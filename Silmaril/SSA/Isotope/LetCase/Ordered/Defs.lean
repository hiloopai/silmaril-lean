module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Closure.Defs
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Defs
public import Silmaril.Raw.SSA.Isotope.Morphism.CaseIter.Monadic

/-! # LetCase primitive theories through the LetIter inclusion

- `caseTheory R`: a LetCase primitive refinement theory `R` together with
  LetCase's abort-sequencing steps.
- `embedTheory R`: the LetIter theory relating `embed a` and `embed b`
  whenever `R` relates `a` and `b`. A LetIter model satisfies it when the
  embedded instances of `R` hold.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Ordered

open Silmaril.Isotope.LetCase.LocallyNameless (AbortSequence TypedRelation)

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

/-- A LetCase primitive theory together with abort sequencing. -/
def caseTheory (R : TypedRelation Empty Φ τ) : TypedRelation Empty Φ τ :=
  fun β a b A => R β a b A ∨ AbortSequence (Ctx.nil : Ctx Empty τ) β a b A

/-- The embedded instances of a LetCase primitive theory, as a LetIter theory. -/
def embedTheory (R : TypedRelation Empty Φ τ) :
    LetIter.LocallyNameless.TypedRelation Empty Φ τ :=
  fun β x y A => ∃ a b, R β a b A ∧ x = Morphism.CaseIter.embed a ∧ y = Morphism.CaseIter.embed b

/-- The empty LetCase primitive theory. -/
def emptyCase : TypedRelation Empty Φ τ := fun _ _ _ _ => False

end Silmaril.Isotope.LetCase.Ordered
