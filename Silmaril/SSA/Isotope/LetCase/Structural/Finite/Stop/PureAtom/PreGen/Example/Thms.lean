module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example

/-! # Regression: a nested pure value as an ordered primitive's operand

Constants `zero one : unit → ()`, binary pure generators
`mixA mixB : () × () → ()`, primitives `lo ≤ hi : () → unit`, and one bound
atom `x`. The operand of `l(m(i))` is the nested pure value `m(i)`, where `i`
is `(x, c())` or `(c(), x)`:
- **the preorder applies through the pure operand**: `lo(m(i)) ⊑ hi(m(i))` is
  derivable and valid in the ordered strong Elgot class. The reverse is not
  derivable;
- **the pure operand is rigid**: `l(m(i)) ⊑ l'(m'(i'))` holds exactly when
  `l ≤ l'`, `m = m'` and `i = i'` (`call_iff`). So even though `lo ≤ hi`:
  - changing the generator, `lo(mixA(x, zero())) ⊑ hi(mixB(x, zero()))`,
  - swapping its input, `lo(mixA(x, zero())) ⊑ hi(mixA(zero(), x))`,
  - changing the inner constant, `lo(mixA(x, zero())) ⊑ hi(mixA(x, one()))`,
  are all neither derivable nor valid.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGenExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreGen (genTheory)

local notation "T" => genTheory (G := Gen) (gsrc := Gen.src) (gty := fun _ => ()) (K := Unit)
  (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.unit)
local notation "Ref" => Refinement false Γ₀ (Ordered.caseTheory T) Δx
local notation "Valid" => OrderedLocallySmallValidity false (Ordered.embedTheory T)

/-- `l(m(i)) ⊑ l'(m'(i'))` exactly when `l ≤ l'`, `m = m'` and `i = i'`. -/
theorem call_iff (l l' : Lv) (m m' : Mix) (i i' : Inp) :
    Ref (call l m i) (call l' m' i') Ty.unit ↔ l ≤ l' ∧ m = m' ∧ i = i' := by
  constructor
  · exact fun h => call_tag h
  · rintro ⟨hl, rfl, rfl⟩
    exact .primitive (Or.inl ⟨(), l, l', (vApp m i).term, hl, rfl, rfl⟩) (dCall l m i).toHasType
      (dCall l' m i).toHasType

/-- Validity is the same comparison. -/
theorem call_valid_iff (l l' : Lv) (m m' : Mix) (i i' : Inp) :
    Valid (Morphism.CaseIter.derivation (dCall l m i))
        (Morphism.CaseIter.derivation (dCall l' m' i')) ↔ l ≤ l' ∧ m = m' ∧ i = i' :=
  (PreGen.refinement_iff_valid (dCall l m i) (dCall l' m' i')).symm.trans (call_iff _ _ _ _ _ _)

theorem call_mono (m : Mix) (i : Inp) : Ref (call .lo m i) (call .hi m i) Ty.unit :=
  (call_iff _ _ _ _ _ _).2 ⟨show Lv.leb .lo .hi = true from rfl, rfl, rfl⟩

theorem call_valid (m : Mix) (i : Inp) :
    Valid (Morphism.CaseIter.derivation (dCall .lo m i))
      (Morphism.CaseIter.derivation (dCall .hi m i)) :=
  (PreGen.refinement_iff_valid (dCall .lo m i) (dCall .hi m i)).1 (call_mono m i)

theorem call_not_back (m : Mix) (i : Inp) : ¬ Ref (call .hi m i) (call .lo m i) Ty.unit :=
  fun h => absurd ((call_iff _ _ _ _ _ _).1 h).1 (show ¬ Lv.leb .hi .lo = true by decide)

/-- Changing the pure generator is rejected, although `lo ≤ hi`. -/
theorem gen_change : ¬ Ref (call .lo .mixA (.xc .zero)) (call .hi .mixB (.xc .zero)) Ty.unit :=
  fun h => absurd ((call_iff _ _ _ _ _ _).1 h).2.1 (show Mix.mixA ≠ Mix.mixB by decide)

theorem gen_change_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dCall .lo .mixA (.xc .zero)))
      (Morphism.CaseIter.derivation (dCall .hi .mixB (.xc .zero))) :=
  fun h => absurd ((call_valid_iff _ _ _ _ _ _).1 h).2.1 (show Mix.mixA ≠ Mix.mixB by decide)

/-- Swapping the generator's input pair is rejected, although `lo ≤ hi`. -/
theorem input_swap : ¬ Ref (call .lo .mixA (.xc .zero)) (call .hi .mixA (.cx .zero)) Ty.unit :=
  fun h => absurd ((call_iff _ _ _ _ _ _).1 h).2.2 (show Inp.xc .zero ≠ Inp.cx .zero by decide)

theorem input_swap_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dCall .lo .mixA (.xc .zero)))
      (Morphism.CaseIter.derivation (dCall .hi .mixA (.cx .zero))) :=
  fun h => absurd ((call_valid_iff _ _ _ _ _ _).1 h).2.2
    (show Inp.xc .zero ≠ Inp.cx .zero by decide)

/-- Changing the constant nested inside the input is rejected, although `lo ≤ hi`. -/
theorem inner_change : ¬ Ref (call .lo .mixA (.xc .zero)) (call .hi .mixA (.xc .one)) Ty.unit :=
  fun h => absurd ((call_iff _ _ _ _ _ _).1 h).2.2 (show Inp.xc .zero ≠ Inp.xc .one by decide)

theorem inner_change_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dCall .lo .mixA (.xc .zero)))
      (Morphism.CaseIter.derivation (dCall .hi .mixA (.xc .one))) :=
  fun h => absurd ((call_valid_iff _ _ _ _ _ _).1 h).2.2
    (show Inp.xc .zero ≠ Inp.xc .one by decide)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGenExample
