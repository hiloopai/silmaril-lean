module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Defs
import Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Model.Thms

/-! # Soundness and completeness for the categorical equation API -/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations

open Silmaril.Isotope.LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]
  [SemilatticeSup ε] [OrderBot ε] [EffectIteration ε]
  {n : Nat} {β : BoundCtx τ n} {A : τ} {e : ε} (pe : ε)
  {a b : Term Φ (Ctx.nil : Ctx Empty τ) β A e}

/-- A derivation in the historical exact theory is a relation in the
categorical equation setoid. -/
theorem related_of_equiv (h : Equiv pe .nil β a.val b.val A) :
    (setoid pe β A e).r a b :=
  .equiv h

/-- A derivation in the historical exact theory equates the new classes. -/
theorem ofTerm_eq_of_equiv (h : Equiv pe .nil β a.val b.val A) :
    ofTerm pe a = ofTerm pe b :=
  Quotient.sound (related_of_equiv pe h)

/-- Class equality implies validity in every admitted categorical model. -/
theorem sound (h : ofTerm pe a = ofTerm pe b) : Valid pe a b :=
  fun da db => (abortClass_eq_iff_repairedLocallySmallValidity pe da db).mp h

/-- Universal validity reflects into class equality at the same effect bound. -/
theorem complete (h : Valid pe a b) : ofTerm pe a = ofTerm pe b := by
  obtain ⟨da⟩ := Derivation.ofHasType a.prop.1
  obtain ⟨db⟩ := Derivation.ofHasType b.prop.1
  exact (abortClass_eq_iff_repairedLocallySmallValidity pe da db).mpr (h da db)

/-- Soundness and completeness at every common effect bound, including top
when the effect order has a top. Bound contexts and terms are arbitrary. -/
theorem ofTerm_eq_iff_valid : ofTerm pe a = ofTerm pe b ↔ Valid pe a b :=
  ⟨sound pe, complete pe⟩

/-- Validity at intrinsically typed endpoints agrees with the existing model
predicate at any exact derivations of those endpoints. -/
theorem valid_iff_repairedLocallySmallValidity
    (da : Derivation Φ (Ctx.nil : Ctx Empty τ) β a.val A)
    (db : Derivation Φ (Ctx.nil : Ctx Empty τ) β b.val A) :
    Valid pe a b ↔ RepairedLocallySmallValidity pe da db :=
  (ofTerm_eq_iff_valid pe).symm.trans (abortClass_eq_iff_repairedLocallySmallValidity pe da db)

end Silmaril.Isotope.LetIter.LocallyNameless.Intrinsic.CategoricalEquations
