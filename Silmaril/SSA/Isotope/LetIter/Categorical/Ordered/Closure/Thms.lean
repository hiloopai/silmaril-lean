module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Closure.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Separation.Defs
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.Closure

/-! # Arbitrary primitive theories through their substitution closure

For any primitive refinement theory `R`, closed under substitution or not:

- `substClosure_substClosed`: its pure substitution closure is
  substitution-closed.
- `refinement_substClosure_iff`: refinement over `substClosure pe R` and
  `AbortSequence` is exactly ordered validity in the locally small class of
  models of `R` itself.
  - The closure is semantically harmless: a lawful ordered model of `R`
    satisfies every pure substitution instance, by the categorical
    substitution lemma (`denote_pure_bsubst`, `denote_bsubst`) and monotone
    composition.
  - Completeness is #7922's iff for the closed theory.

The derivation relation uses the closure, not `R` alone. A claim about
`Refinement` over `R` without the closure is not made.
-/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered

open Silmaril.Isotope.LetIter.LocallyNameless (Derivation Refinement TypedRelation Tm)
open LetIter.Semantics.Categorical.Syntactic (SubstClosed repairedTheory)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {R : TypedRelation Empty Φ τ}

theorem substClosure_substClosed : SubstClosed pe (substClosure pe R) :=
  ClosureProofs.substClosed pe

/-- **Soundness and completeness for an arbitrary primitive theory.** -/
theorem refinement_substClosure_iff {n : Nat} {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ (Ctx.nil : Ctx Empty τ) β a A) (db : Derivation Φ (Ctx.nil : Ctx Empty τ) β b A) :
    Refinement pe (Ctx.nil : Ctx Empty τ) (repairedTheory (substClosure pe R)) β a b A ↔
      OrderedLocallySmallValidity pe R da db :=
  ClosureProofs.refinement_iff pe da db

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered
