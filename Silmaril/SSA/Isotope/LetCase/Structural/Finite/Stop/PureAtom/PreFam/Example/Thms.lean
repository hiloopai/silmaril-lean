module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Example

/-! # Regression: two pure generators `f g : Three → Three`

Two generators of the same type `Three → Three`, primitives `lo ≤ hi : () → Three`,
a bound atom `x` and a bound `y : Three`:
- **independent tables**: `f(c₀)` and `g(c₀)` are unrelated either way. A model
  may give the two generators different results at the same literal
  (`fAt_gAt_sep`, `fAt_gAt_sep_valid`);
- **composition order matters**: `f(g(y))` and `g(f(y))` are unrelated either
  way (`fg_gf_sep`, `fg_gf_sep_valid`);
- **a repeated composite agrees**: `let a = f(g(y)) in let b = f(g(y)) in (a, b)`
  and `let a = f(g(y)) in (a, a)` refine each other and are valid both ways
  (`twiceFG_dupFG`, `twiceFG_dupFG_valid`);
- **an effectful argument under the composite is kept once**: `f(g(l(x)))` is
  derivably the lookup of `g` then of `f` on the result of `l(x)`
  (`fgEff_lookup`). It is neither below nor above `f(c₀)` (`fgEff_not_dropped`),
  and `f(g(l(x))) ⊑ f(g(l'(x)))` exactly when `l ≤ l'` (`fgEff_iff`,
  `fgEff_valid_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFamExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreEnum (ETy look proj)
open PreFam (FSig famTheory famTable FEff)
open PreEnumExample (Three c₀ c₁ c₂ T3)
open PreGenExample (Lv N)

local notation "T" => famTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => T3) (J := Two)
  (din := fun _ => Three) (dout := fun _ => Three)
local notation "Ref" => Refinement FEff.pure Γ₀ (Ordered.caseTheory T) Δ₂
local notation "Valid" => OrderedLocallySmallValidity FEff.pure (Ordered.embedTheory T)

/-- **Independent tables**: the two generators may differ at the same literal. -/
theorem fAt_gAt_sep : ¬ Ref (fAt c₀) (gAt c₀) T3 ∧ ¬ Ref (gAt c₀) (fAt c₀) T3 :=
  fAt_gAt_sep_proof

theorem fAt_gAt_sep_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dFAt c₀)) (Morphism.CaseIter.derivation (dGAt c₀)) :=
  fun h => fAt_gAt_sep.1 ((PreFam.refinement_iff_valid _ _).2 h)

/-- **Composition order matters.** -/
theorem fg_gf_sep : ¬ Ref fg gf T3 ∧ ¬ Ref gf fg T3 :=
  fg_gf_sep_proof

theorem fg_gf_sep_valid :
    ¬ Valid (Morphism.CaseIter.derivation dFG) (Morphism.CaseIter.derivation dGF) :=
  fun h => fg_gf_sep.1 ((PreFam.refinement_iff_valid _ _).2 h)

/-- **A repeated composite agrees.** -/
theorem twiceFG_dupFG :
    Ref twiceFG dupFG (.product T3 T3) ∧ Ref dupFG twiceFG (.product T3 T3) :=
  twiceFG_dupFG_proof

theorem twiceFG_dupFG_valid :
    Valid (Morphism.CaseIter.derivation dTwiceFG) (Morphism.CaseIter.derivation dDupFG) ∧
      Valid (Morphism.CaseIter.derivation dDupFG) (Morphism.CaseIter.derivation dTwiceFG) :=
  ⟨(PreFam.refinement_iff_valid dTwiceFG dDupFG).1 twiceFG_dupFG.1,
    (PreFam.refinement_iff_valid dDupFG dTwiceFG).1 twiceFG_dupFG.2⟩

/-- **The effectful argument is evaluated once and looked up by `g`, then by `f`.** -/
theorem fgEff_lookup (l : Lv) :
    Equiv FEff.pure Γ₀ Δ₂ (fgEff l)
      (.let₁ (.let₁ (call l) (look Three (proj jg famTable))) (look Three (proj jf famTable))) T3 :=
  PreFam.fSeq_equiv (dFGEff l).toHasType

/-- **The effectful argument is not dropped.** -/
theorem fgEff_not_dropped (l : Lv) : ¬ Ref (fgEff l) (fAt c₀) T3 ∧ ¬ Ref (fAt c₀) (fgEff l) T3 :=
  ⟨fgEff_not_fAt_proof l, fAt_not_fgEff_proof l⟩

/-- `f(g(l(x))) ⊑ f(g(l'(x)))` exactly when `l ≤ l'`. -/
theorem fgEff_iff (l l' : Lv) : Ref (fgEff l) (fgEff l') T3 ↔ l ≤ l' := by
  constructor
  · exact fun h => fgEff_le_proof h
  · intro hl
    exact .op (.op (.primitive (Or.inl ⟨(), l, l', .bv 1, hl, rfl, rfl⟩) (dCallL l).toHasType
      (dCallL l').toHasType))

theorem fgEff_valid_iff (l l' : Lv) :
    Valid (Morphism.CaseIter.derivation (dFGEff l)) (Morphism.CaseIter.derivation (dFGEff l')) ↔
      l ≤ l' :=
  (PreFam.refinement_iff_valid (dFGEff l) (dFGEff l')).symm.trans (fgEff_iff l l')

theorem fgEff_not_back : ¬ Ref (fgEff .hi) (fgEff .lo) T3 :=
  fun h => absurd ((fgEff_iff _ _).1 h) (show ¬ Lv.leb .hi .lo = true by decide)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFamExample
