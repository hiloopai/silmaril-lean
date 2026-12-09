module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Example

/-! # Regression: a pure pair result and a pure unit result

Pure `split : () → () × ()` and `note : unit → unit`, primitives
`lo ≤ hi : () × () → unit`, one bound atom `x`:
- **expansion**: `split(x)` is derivably
  `let y = x in (fst (split y), snd (split y))` (`split_expand`), and
  `note(t)` is derivably `let _ = t in ()` for the effectful `t = prog l o`
  (`noted_expand`). The effect is kept once;
- **both projections of the pure pair**: with `prog l o` the program
  `let (a, b) = split(x) in l(a, b)` (`keep`) or `l(b, a)` (`swap`),
  `prog l o ⊑ prog l' o'` holds exactly when `l ≤ l'` and `o = o'`
  (`prog_iff`, `prog_valid_iff`). Swapping the projections is
  rejected although `lo ≤ hi` (`swap_rejected`, `swap_rejected_valid`);
- **effectful argument to a pure unit result**: `note(prog l o)` follows the
  same comparison (`noted_iff`). Its effect is not discarded: it is neither
  below nor above `()` (`noted_not_unit`, `unit_not_noted`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreProd (PrSig prodTheory)
open PreGenExample (Lv N Δx)

local notation "T" => prodTheory (G := PG) (gsrc := PG.src) (gtrg := PG.trg) (K := Unit)
  (P := fun _ => Lv) (src := fun _ => Ty.product N N) (trg := fun _ => Ty.unit)
local notation "Ref" => Refinement false Γ₀ (Ordered.caseTheory T) Δx
local notation "Valid" => OrderedLocallySmallValidity false (Ordered.embedTheory T)

/-- **Decoding roundtrip** for the pair result: `split(x)` is the tuple of its
two leaf projections, after binding `x` once. -/
theorem split_expand :
    Equiv false Γ₀ Δx (.op (PrSig.gen .split : Sig) (.bv 0))
      (.let₁ (.bv 0) (.pair (.let₂ (.op (PrSig.gen .split : Sig) (.bv 0)) (.bv 1))
        (.let₂ (.op (PrSig.gen .split : Sig) (.bv 0)) (.bv 0)))) (Ty.product N N) :=
  PreProd.expand_equiv (gsrc := PG.src) (gtrg := PG.trg) (P := fun _ => Lv) .split
    (t := .bv 0) vX.derivation.toHasType

/-- **The unit result keeps its effectful argument once**: `note(t) ≡ let _ = t in ()`. -/
theorem noted_expand (l : Lv) (o : Ord) :
    Equiv false Γ₀ Δx (noted l o) (.let₁ (prog l o) .unit) Ty.unit :=
  PreProd.expand_equiv (gsrc := PG.src) (gtrg := PG.trg) (P := fun _ => Lv) .note
    (dProg l o).toHasType

/-- `let (a, b) = split(x) in l(…)` refines `… l'(…)` exactly when `l ≤ l'` and
the operand order agrees. -/
theorem prog_iff (l l' : Lv) (o o' : Ord) :
    Ref (prog l o) (prog l' o') Ty.unit ↔ l ≤ l' ∧ o = o' := by
  constructor
  · exact fun h => prog_tag_of_refinement h
  · rintro ⟨hl, rfl⟩
    exact .let₂ (Refinement.refl (.op (f := (PrSig.gen .split : Sig)) vX.derivation.toHasType))
      (.primitive (Or.inl ⟨(), l, l', (vArg o).term, hl, rfl, rfl⟩)
        (.op (f := (PrSig.prim () l : Sig)) (vArg o).derivation.toHasType)
        (.op (f := (PrSig.prim () l' : Sig)) (vArg o).derivation.toHasType))

theorem prog_valid_iff (l l' : Lv) (o o' : Ord) :
    Valid (Morphism.CaseIter.derivation (dProg l o)) (Morphism.CaseIter.derivation (dProg l' o')) ↔
      l ≤ l' ∧ o = o' :=
  (PreProd.refinement_iff_valid (dProg l o) (dProg l' o')).symm.trans (prog_iff _ _ _ _)

theorem prog_mono (o : Ord) : Ref (prog .lo o) (prog .hi o) Ty.unit :=
  (prog_iff _ _ _ _).2 ⟨show Lv.leb .lo .hi = true from rfl, rfl⟩

theorem prog_not_back (o : Ord) : ¬ Ref (prog .hi o) (prog .lo o) Ty.unit :=
  fun h => absurd ((prog_iff _ _ _ _).1 h).1 (show ¬ Lv.leb .hi .lo = true by decide)

/-- Swapping the two projections of the pure pair is rejected, although `lo ≤ hi`. -/
theorem swap_rejected : ¬ Ref (prog .lo .keep) (prog .hi .swap) Ty.unit :=
  fun h => absurd ((prog_iff _ _ _ _).1 h).2 (show Ord.keep ≠ Ord.swap by decide)

theorem swap_rejected_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dProg .lo .keep))
      (Morphism.CaseIter.derivation (dProg .hi .swap)) :=
  fun h => absurd ((prog_valid_iff _ _ _ _).1 h).2 (show Ord.keep ≠ Ord.swap by decide)

/-- `note(prog l o) ⊑ note(prog l' o')` exactly when `l ≤ l'` and `o = o'`. -/
theorem noted_iff (l l' : Lv) (o o' : Ord) :
    Ref (noted l o) (noted l' o') Ty.unit ↔ l ≤ l' ∧ o = o' := by
  constructor
  · exact fun h => noted_tag_of_refinement h
  · intro h
    exact .op ((prog_iff _ _ _ _).2 h)

theorem noted_valid_iff (l l' : Lv) (o o' : Ord) :
    Valid (Morphism.CaseIter.derivation (dNoted l o))
        (Morphism.CaseIter.derivation (dNoted l' o')) ↔ l ≤ l' ∧ o = o' :=
  (PreProd.refinement_iff_valid (dNoted l o) (dNoted l' o')).symm.trans (noted_iff _ _ _ _)

/-- The pure unit result does not discard the effect of its argument. -/
theorem noted_effect (l : Lv) (o : Ord) :
    ¬ Ref (noted l o) .unit Ty.unit ∧ ¬ Ref .unit (noted l o) Ty.unit :=
  ⟨noted_not_unit l o, unit_not_noted l o⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdExample
