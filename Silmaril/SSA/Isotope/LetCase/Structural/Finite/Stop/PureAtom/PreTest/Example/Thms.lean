module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Example

/-! # Regression: a pure test on two input atoms

The pure test `test : () → unit + unit`, primitives `lo ≤ hi : () → unit`, and
input atoms `x, y`. Every statement is read back from the test models through
`refinement_iff_trun_atomic`, with both slots tested (`S₂ = [x, y]`).

- **distinct atom operands are separated**: `use lo x ⋢ use hi y`, although
  `lo ≤ hi` (`distinct`, `distinct_valid`). The model answering `inl` only at
  the code of `x` separates them; the term language has no equality test on
  atoms;
- **a repeated test below a request is resolved**: `rep l`, which tests `x`
  again after the request `l(x)`, is equivalent to `once l`, where the second
  test is replaced by its known answer (`rep_equiv`, `rep_valid`);
- **a pure test commutes with a request**: testing `x` after `l(x)` is testing
  it before, with `l(x)` in both branches (`after_equiv`);
- **requests are not merged**: `once l ⋢ use l x`. The two requests of
  `once l` are both observed (`once_not_use`);
- `use lo z ⊑ use hi z` (`use_mono`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.unit) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δ₂
local notation "Valid" => OrderedLocallySmallValidity TEff.pure (Ordered.embedTheory T)

/-- **Distinct atom operands are separated**, although `lo ≤ hi`. -/
theorem distinct : ¬ Ref (use .lo ix) (use .hi iy) Ty.unit :=
  distinct_proof

theorem distinct_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dUse .lo ix))
      (Morphism.CaseIter.derivation (dUse .hi iy)) :=
  fun h => distinct ((PreTest.refinement_iff_valid_atomic Δ₂_atomic S₂ nodup_S₂ S₂_slots
    (args_use _ _) (args_use _ _) _ _).2 h)

/-- **A repeated test below a request is resolved.** -/
theorem rep_equiv (l : Lv) : Ref (rep l) (once l) Ty.unit ∧ Ref (once l) (rep l) Ty.unit :=
  rep_proof l

theorem rep_valid (l : Lv) :
    Valid (Morphism.CaseIter.derivation (dRep l)) (Morphism.CaseIter.derivation (dOnce l)) :=
  (PreTest.refinement_iff_valid_atomic Δ₂_atomic S₂ nodup_S₂ S₂_slots (args_rep l)
    (args_once l) _ _).1 (rep_equiv l).1

/-- **A pure test commutes with a request.** -/
theorem after_equiv (l : Lv) :
    Ref (after l) (before l) Ty.unit ∧ Ref (before l) (after l) Ty.unit :=
  after_proof l

/-- **Requests are not merged**: `once l` makes two requests where `use l x`
makes one. -/
theorem once_not_use (l : Lv) : ¬ Ref (once l) (use l ix) Ty.unit :=
  once_not_use_proof l

theorem use_mono (z : Fin 2) : Ref (use .lo z) (use .hi z) Ty.unit :=
  use_mono_proof z

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestExample
