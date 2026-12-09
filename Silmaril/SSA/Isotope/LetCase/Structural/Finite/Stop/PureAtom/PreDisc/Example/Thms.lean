module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc.Example

/-! # Regression: one pure discriminator

The pure discriminator `d : unit → unit + unit`, primitives `lo ≤ hi : () → unit`
and one bound atom `x`:
- **repeated tests agree**: `let a = d() in let b = d() in (a, b)` and
  `let a = d() in (a, a)` refine each other and are equal in every model of the
  class (`twice_dup`, `twice_dup_valid`). A fresh answer at each call would
  separate them;
- **opposite tags are separated**: `d()` is neither below nor above the literal
  `inl ()`, because the other tag is realized (`d_lit`, `d_lit_valid`);
- **an effectful argument is kept once**: `d(l(x)) ≡ let _ = l(x) in d()`
  (`dEff_seq`). `d(l(x))` is neither below nor above `d()`
  (`dEff_not_dropped`). The preorder applies through it:
  `d(l(x)) ⊑ d(l'(x))` exactly when `l ≤ l'` (`dEff_iff`, `dEff_valid_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDiscExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreDisc (DSig dCall discTheory DEff)
open PreGenExample (Lv N Δx)

local notation "T" => discTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.unit)
local notation "Ref" => Refinement DEff.pure Γ₀ (Ordered.caseTheory T) Δx
local notation "Valid" => OrderedLocallySmallValidity DEff.pure (Ordered.embedTheory T)

/-- **Repeated tests of `d` agree.** -/
theorem twice_dup : Ref twice dup (.product B B) ∧ Ref dup twice (.product B B) :=
  twice_dup_proof

theorem twice_dup_valid :
    Valid (Morphism.CaseIter.derivation dTwice) (Morphism.CaseIter.derivation dDup) ∧
      Valid (Morphism.CaseIter.derivation dDup) (Morphism.CaseIter.derivation dTwice) :=
  ⟨(PreDisc.refinement_iff_valid dTwice dDup).1 twice_dup.1,
    (PreDisc.refinement_iff_valid dDup dTwice).1 twice_dup.2⟩

/-- **Opposite tags are separated**: `d()` is not identified with `inl ()`. -/
theorem d_lit : ¬ Ref dCall litL B ∧ ¬ Ref litL dCall B :=
  d_lit_proof

theorem d_lit_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dDer (Δ := Δx))) (Morphism.CaseIter.derivation dLitL) ∧
      ¬ Valid (Morphism.CaseIter.derivation dLitL) (Morphism.CaseIter.derivation (dDer (Δ := Δx))) :=
  ⟨fun h => d_lit.1 ((PreDisc.refinement_iff_valid _ _).2 h),
    fun h => d_lit.2 ((PreDisc.refinement_iff_valid _ _).2 h)⟩

/-- **The effectful argument is sequenced once**: `d(l(x)) ≡ let _ = l(x) in d()`. -/
theorem dEff_seq (l : Lv) : Equiv DEff.pure Γ₀ Δx (dEff l) (.let₁ (call l) dCall) B :=
  PreDisc.dSeq_equiv (dDEff l).toHasType

/-- **The effectful argument is not dropped.** -/
theorem dEff_not_dropped (l : Lv) : ¬ Ref (dEff l) dCall B ∧ ¬ Ref dCall (dEff l) B :=
  ⟨dEff_not_d_proof l, d_not_dEff_proof l⟩

/-- `d(l(x)) ⊑ d(l'(x))` exactly when `l ≤ l'`. -/
theorem dEff_iff (l l' : Lv) : Ref (dEff l) (dEff l') B ↔ l ≤ l' := by
  constructor
  · exact fun h => dEff_le_proof h
  · intro hl
    exact .op (.primitive (Or.inl ⟨(), l, l', .bv 0, hl, rfl, rfl⟩) (dCallL l).toHasType
      (dCallL l').toHasType)

theorem dEff_valid_iff (l l' : Lv) :
    Valid (Morphism.CaseIter.derivation (dDEff l)) (Morphism.CaseIter.derivation (dDEff l')) ↔
      l ≤ l' :=
  (PreDisc.refinement_iff_valid (dDEff l) (dDEff l')).symm.trans (dEff_iff l l')

theorem dEff_not_back : ¬ Ref (dEff .hi) (dEff .lo) B :=
  fun h => absurd ((dEff_iff _ _).1 h) (show ¬ Lv.leb .hi .lo = true by decide)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDiscExample
