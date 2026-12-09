module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Example

/-! # Regression: a pure generator `d : Three → Three`

`Three = unit + (unit + unit)` with values `c₀ c₁ c₂`, the pure generator
`d : Three → Three`, primitives `lo ≤ hi : () → Three`, a bound atom `x` and a
bound `y : Three`:
- **equal inputs select the same entry**: `let a = d(y) in let b = d(y) in (a, b)`
  and `let a = d(y) in (a, a)` refine each other and are equal in every model of
  the class, at a variable input (`twice_dup`, `twice_dup_valid`);
- **distinct inputs may differ**: for distinct literals `p ≠ q`, `d(p)` and `d(q)`
  are unrelated either way. The identity truth table separates them
  (`dAt_sep`, `dAt_sep_valid`, `three_sep`);
- **an effectful argument is evaluated once and looked up**:
  `d(l(x)) ≡ let y = l(x) in look Three table` (`dEff_lookup`). `d(l(x))` is
  neither below nor above `d(c₀)` (`dEff_not_dropped`). The preorder applies
  through it: `d(l(x)) ⊑ d(l'(x))` exactly when `l ≤ l'` (`dEff_iff`,
  `dEff_valid_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreEnum (ESig ETy enumTheory EEff look table)
open PreGenExample (Lv N)

local notation "T" => enumTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => T3) (In := Three)
  (Out := Three)
local notation "Ref" => Refinement EEff.pure Γ₀ (Ordered.caseTheory T) Δ₂
local notation "Valid" => OrderedLocallySmallValidity EEff.pure (Ordered.embedTheory T)

/-- **Equal inputs select the same entry.** -/
theorem twice_dup : Ref twice dup (.product T3 T3) ∧ Ref dup twice (.product T3 T3) :=
  twice_dup_proof

theorem twice_dup_valid :
    Valid (Morphism.CaseIter.derivation dTwice) (Morphism.CaseIter.derivation dDup) ∧
      Valid (Morphism.CaseIter.derivation dDup) (Morphism.CaseIter.derivation dTwice) :=
  ⟨(PreEnum.refinement_iff_valid dTwice dDup).1 twice_dup.1,
    (PreEnum.refinement_iff_valid dDup dTwice).1 twice_dup.2⟩

/-- **Distinct inputs may select different results.** -/
theorem dAt_sep {p q : Three.Idx} (hpq : p ≠ q) :
    ¬ Ref (dAt p) (dAt q) T3 ∧ ¬ Ref (dAt q) (dAt p) T3 :=
  ⟨dAt_sep_proof hpq, dAt_sep_proof (Ne.symm hpq)⟩

theorem dAt_sep_valid {p q : Three.Idx} (hpq : p ≠ q) :
    ¬ Valid (Morphism.CaseIter.derivation (dDAt p)) (Morphism.CaseIter.derivation (dDAt q)) :=
  fun h => (dAt_sep hpq).1 ((PreEnum.refinement_iff_valid _ _).2 h)

/-- The three values pairwise separate. -/
theorem three_sep :
    ¬ Ref (dAt c₀) (dAt c₁) T3 ∧ ¬ Ref (dAt c₁) (dAt c₂) T3 ∧ ¬ Ref (dAt c₀) (dAt c₂) T3 :=
  ⟨(dAt_sep (fun h => by cases h)).1, (dAt_sep (fun h => by cases h)).1,
    (dAt_sep (fun h => by cases h)).1⟩

/-- **The effectful argument is evaluated once and looked up in the table.** -/
theorem dEff_lookup (l : Lv) :
    Equiv EEff.pure Γ₀ Δ₂ (dEff l) (.let₁ (call l) (look Three table)) T3 :=
  PreEnum.eSeq_equiv (dDEff l).toHasType

/-- **The effectful argument is not dropped.** -/
theorem dEff_not_dropped (l : Lv) : ¬ Ref (dEff l) (dAt c₀) T3 ∧ ¬ Ref (dAt c₀) (dEff l) T3 :=
  ⟨dEff_not_dAt_proof l, dAt_not_dEff_proof l⟩

/-- `d(l(x)) ⊑ d(l'(x))` exactly when `l ≤ l'`. -/
theorem dEff_iff (l l' : Lv) : Ref (dEff l) (dEff l') T3 ↔ l ≤ l' := by
  constructor
  · exact fun h => dEff_le_proof h
  · intro hl
    exact .op (.primitive (Or.inl ⟨(), l, l', .bv 1, hl, rfl, rfl⟩) (dCallL l).toHasType
      (dCallL l').toHasType)

theorem dEff_valid_iff (l l' : Lv) :
    Valid (Morphism.CaseIter.derivation (dDEff l)) (Morphism.CaseIter.derivation (dDEff l')) ↔
      l ≤ l' :=
  (PreEnum.refinement_iff_valid (dDEff l) (dDEff l')).symm.trans (dEff_iff l l')

theorem dEff_not_back : ¬ Ref (dEff .hi) (dEff .lo) T3 :=
  fun h => absurd ((dEff_iff _ _).1 h) (show ¬ Lv.leb .hi .lo = true by decide)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumExample
