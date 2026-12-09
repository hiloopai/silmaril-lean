module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Example

/-! # Regression: a pure Boolean discriminator `d : B → B`

The pure discriminator `d : B → B`, primitives `lo ≤ hi : () → B`, a bound atom
`x` and a bound Boolean `y`:
- **equal inputs select the same entry**: `let a = d(y) in let b = d(y) in (a, b)`
  and `let a = d(y) in (a, a)` refine each other and are equal in every model of
  the class (`twice_dup`, `twice_dup_valid`). This holds at a variable input;
- **distinct inputs may differ**: `d(inl ())` and `d(inr ())` are not related
  either way. The truth table `(true, false)` separates them (`dL_dR`,
  `dL_dR_valid`);
- **an effectful argument is evaluated once and dispatched**:
  `d(l(x)) ≡ let y = l(x) in case y of inl _ => fst table | inr _ => snd table`
  (`dEff_dispatch`). `d(l(x))` is neither below nor above `d(inl ())`
  (`dEff_not_dropped`). The preorder applies through it:
  `d(l(x)) ⊑ d(l'(x))` exactly when `l ≤ l'` (`dEff_iff`, `dEff_valid_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreTable (TSig BTy dL dR table dispatch tableTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tableTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => BTy)
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δ₂
local notation "Valid" => OrderedLocallySmallValidity TEff.pure (Ordered.embedTheory T)

/-- **Equal inputs select the same entry.** -/
theorem twice_dup : Ref twice dup (.product BTy BTy) ∧ Ref dup twice (.product BTy BTy) :=
  twice_dup_proof

theorem twice_dup_valid :
    Valid (Morphism.CaseIter.derivation dTwice) (Morphism.CaseIter.derivation dDup) ∧
      Valid (Morphism.CaseIter.derivation dDup) (Morphism.CaseIter.derivation dTwice) :=
  ⟨(PreTable.refinement_iff_valid dTwice dDup).1 twice_dup.1,
    (PreTable.refinement_iff_valid dDup dTwice).1 twice_dup.2⟩

/-- **Distinct inputs may select different tags.** -/
theorem dL_dR : ¬ Ref dL dR BTy ∧ ¬ Ref dR dL BTy :=
  dL_dR_proof

theorem dL_dR_valid :
    ¬ Valid (Morphism.CaseIter.derivation dDL) (Morphism.CaseIter.derivation dDR) ∧
      ¬ Valid (Morphism.CaseIter.derivation dDR) (Morphism.CaseIter.derivation dDL) :=
  ⟨fun h => dL_dR.1 ((PreTable.refinement_iff_valid _ _).2 h),
    fun h => dL_dR.2 ((PreTable.refinement_iff_valid _ _).2 h)⟩

/-- **The effectful argument is evaluated once and dispatched to the table.** -/
theorem dEff_dispatch (l : Lv) :
    Equiv TEff.pure Γ₀ Δ₂ (dEff l) (.let₁ (call l) (dispatch table)) BTy :=
  PreTable.tSeq_equiv (dDEff l).toHasType

/-- **The effectful argument is not dropped.** -/
theorem dEff_not_dropped (l : Lv) : ¬ Ref (dEff l) dL BTy ∧ ¬ Ref dL (dEff l) BTy :=
  ⟨dEff_not_dL_proof l, dL_not_dEff_proof l⟩

/-- `d(l(x)) ⊑ d(l'(x))` exactly when `l ≤ l'`. -/
theorem dEff_iff (l l' : Lv) : Ref (dEff l) (dEff l') BTy ↔ l ≤ l' := by
  constructor
  · exact fun h => dEff_le_proof h
  · intro hl
    exact .op (.primitive (Or.inl ⟨(), l, l', .bv 1, hl, rfl, rfl⟩) (dCallL l).toHasType
      (dCallL l').toHasType)

theorem dEff_valid_iff (l l' : Lv) :
    Valid (Morphism.CaseIter.derivation (dDEff l)) (Morphism.CaseIter.derivation (dDEff l')) ↔
      l ≤ l' :=
  (PreTable.refinement_iff_valid (dDEff l) (dDEff l')).symm.trans (dEff_iff l l')

theorem dEff_not_back : ¬ Ref (dEff .hi) (dEff .lo) BTy :=
  fun h => absurd ((dEff_iff _ _).1 h) (show ¬ Lv.leb .hi .lo = true by decide)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableExample
