module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Thms
public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Example.Defs

/-! # Regression: `lo ⊑ hi` on `unit → unit + unit`, strictly

With no other primitives (`Ψ = PEmpty`), `lo, hi : unit → unit + unit`:
- `forward`: `lo(y) ⊑ hi(y)` natively, for the bound `y : unit`, and hence in
  every ordered strong Elgot model of the theory;
- `backward_not_refinement`: `hi(y) ⊑ lo(y)` is not natively derivable;
- `backward_not_valid`: nor valid in the ordered strong Elgot class.
-/

public section

namespace Silmaril.Isotope.LetCase.Ordered.Directed.Example

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open scoped LetSeq.StraightLine.Structural

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
local notation "Sig" => DirSig PEmpty U C2

theorem forward :
    Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) (caseTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2)))
      (BoundCtx.nil.snoc U) (.op .lo (.bv 0)) (.op .hi (.bv 0)) C2 :=
  lo_le_hi .bv

theorem forward_valid :
    OrderedLocallySmallValidity false (embedTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2)))
      (Morphism.CaseIter.derivation (dOp (Ψ := PEmpty) (S := U) (T := C2) .lo))
      (Morphism.CaseIter.derivation (dOp (Ψ := PEmpty) (S := U) (T := C2) .hi)) :=
  valid_of_refinement false forward _ _

theorem backward_not_refinement :
    ¬ Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) (caseTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2)))
      (BoundCtx.nil.snoc U) (.op .hi (.bv 0)) (.op .lo (.bv 0)) C2 :=
  not_refinement_reverse (Ψ := PEmpty) (T := C2) PUnit.unit

theorem backward_not_valid :
    ¬ OrderedLocallySmallValidity false (embedTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2)))
      (Morphism.CaseIter.derivation (dOp (Ψ := PEmpty) (S := U) (T := C2) .hi))
      (Morphism.CaseIter.derivation (dOp (Ψ := PEmpty) (S := U) (T := C2) .lo)) :=
  not_valid_reverse (Ψ := PEmpty) (T := C2) PUnit.unit

end Silmaril.Isotope.LetCase.Ordered.Directed.Example
