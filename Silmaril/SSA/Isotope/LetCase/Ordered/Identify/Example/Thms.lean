module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Identify.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Identify.Thms

/-! # Regression: ordered Elgot conservativity with two identified primitives

With `g` identified with `f`, over a bound `y : unit`:
- `swapL_valid`: `let x = g(y) in f(y) ≤ let x = f(y) in g(y)` holds in every
  locally small ordered strong Elgot model of the identification theory,
  because both sides collapse to `let x = f(y) in f(y)`;
- `swapR_refines`: the converse native refinement is recovered from Elgot
  validity alone, through the conservativity iff.
-/

public section

namespace Silmaril.Isotope.LetCase.Ordered.Identify.Example

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open scoped LetSeq.StraightLine.Structural

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

theorem swapL_valid :
    OrderedLocallySmallValidity false (embedTheory (identTheory toF))
      (Morphism.CaseIter.derivation dL) (Morphism.CaseIter.derivation dR) :=
  (refinement_iff_valid toF dL dR).1
    ((refinement_iff_collapse toF dL dR).2 (Refinement.refl (.let₁ (.op .bv) (.op (.bv (ι := 1))))))

theorem swapR_valid :
    OrderedLocallySmallValidity false (embedTheory (identTheory toF))
      (Morphism.CaseIter.derivation dR) (Morphism.CaseIter.derivation dL) :=
  (refinement_iff_valid toF dR dL).1
    ((refinement_iff_collapse toF dR dL).2 (Refinement.refl (.let₁ (.op .bv) (.op (.bv (ι := 1))))))

theorem swapR_refines :
    Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) (caseTheory (identTheory toF)) βy swapR swapL C2 :=
  (refinement_iff_valid toF dR dL).2 swapR_valid

end Silmaril.Isotope.LetCase.Ordered.Identify.Example
