module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Example

/-! # Regression: a pure generator returning a sum with an atom payload

A pure generator `h : Three → (() + unit)` and primitives `lo ≤ hi : () → unit`.
`use l p` is `case h(p) of inl a => l(a) | inr _ => ()`, so the payload returned
by `h` is the operand of `l`:
- **iff**: `use l p ⊑ use l' p'` is derivable, equivalently valid in the ordered
  strong Elgot class, exactly when `l ≤ l'` and `p = p'` (`use_iff`,
  `use_valid_iff`);
- **a payload change is observable**: `use lo c₀ ⋢ use hi c₁`, although `lo ≤ hi`.
  The value table tagging every input `inl` with a distinct atom payload
  separates them (`payload_change`, `payload_change_valid`);
- **a tag change is observable**: `use hi c₁ ⋢ use lo c₀`. The value table tagging
  `c₁` with `inr` separates them, since `use hi c₁` then returns `()` at once
  (`tag_change`, `tag_change_valid`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreResExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreRes (resTheory REff)
open PreEnumExample (Three c₀ c₁ c₂ T3)
open PreGenExample (Lv N)

local notation "T" => resTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.unit) (J := One)
  (din := fun _ => Three) (dout := fun _ => R)
local notation "Ref" => Refinement REff.pure Γ₀ (Ordered.caseTheory T)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)
local notation "Valid" => OrderedLocallySmallValidity REff.pure (Ordered.embedTheory T)

/-- `use l p ⊑ use l' p'` exactly when `l ≤ l'` and `p = p'`. -/
theorem use_iff (l l' : Lv) (p p' : Three.Idx) :
    Ref (use l p) (use l' p') Ty.unit ↔ l ≤ l' ∧ p = p' := by
  constructor
  · exact fun h => use_le_proof h
  · rintro ⟨hl, rfl⟩
    exact .case (Refinement.refl (.op (f := hOp) (PreEnum.ETy.litDerivation p).toHasType))
      (.primitive (Or.inl ⟨(), l, l', .bv 0, hl, rfl, rfl⟩) (.op .bv) (.op .bv))
      (Refinement.refl .unit)

theorem use_valid_iff (l l' : Lv) (p p' : Three.Idx) :
    Valid (Morphism.CaseIter.derivation (dUse l p)) (Morphism.CaseIter.derivation (dUse l' p')) ↔
      l ≤ l' ∧ p = p' :=
  (PreRes.refinement_iff_valid (dUse l p) (dUse l' p')).symm.trans (use_iff _ _ _ _)

/-- **A payload change is observable**, although `lo ≤ hi`. -/
theorem payload_change : ¬ Ref (use .lo c₀) (use .hi c₁) Ty.unit :=
  payload_change_proof

theorem payload_change_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dUse .lo c₀))
      (Morphism.CaseIter.derivation (dUse .hi c₁)) :=
  fun h => payload_change ((PreRes.refinement_iff_valid _ _).2 h)

/-- **A tag change is observable.** -/
theorem tag_change : ¬ Ref (use .hi c₁) (use .lo c₀) Ty.unit :=
  tag_change_proof

theorem tag_change_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dUse .hi c₁))
      (Morphism.CaseIter.derivation (dUse .lo c₀)) :=
  fun h => tag_change ((PreRes.refinement_iff_valid _ _).2 h)

theorem use_mono (p : Three.Idx) : Ref (use .lo p) (use .hi p) Ty.unit :=
  (use_iff _ _ _ _).2 ⟨show Lv.leb .lo .hi = true from rfl, rfl⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreResExample
