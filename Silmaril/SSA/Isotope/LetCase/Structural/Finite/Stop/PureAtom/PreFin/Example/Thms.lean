module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Example

/-! # Regression: pure generators with a product input

A pure generator `h : (unit + unit) × (unit + unit) → () + unit`, a pure generator
`g : unit × (unit + unit) → () + unit`, and primitives `lo ≤ hi : () → unit`.
`use l p` is `case h(p) of inl a => l(a) | inr _ => ()`, so the payload returned
by `h` at the pair `p` is the operand of `l`:
- **iff**: `use l p ⊑ use l' p'` is derivable, equivalently valid in the ordered
  strong Elgot class, exactly when `l ≤ l'` and `p = p'` (`use_iff`,
  `use_valid_iff`). So the four pairs select four different payloads: the value
  table tagging every input `inl` with a distinct atom payload separates them;
- **payload changes are observable**: `use lo (b₀, b₀) ⋢ use hi (b₀, b₁)` (the
  pairs differ in the second bit) and `use lo (b₀, b₁) ⋢ use hi (b₁, b₀)`,
  although `lo ≤ hi` (`payload_change_snd`, `payload_change_swap`);
- **a tag change is observable**: `use hi (b₀, b₁) ⋢ use lo (b₀, b₀)` (`tag_change`).

The argument of `g` in `g((l(x), b))` is effectful, and its unit factor is the
effectful call:
- **lookup binds the argument once** (`callG_equiv`):
  `g((l(x), b)) ≡ let y = (l(x), b) in look (proj g famTable)`, derivably;
- **the run makes the call once** (`finrun_callG`): in every value-table model it
  is the call `l(x)` followed by the table entry at `((), b)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreFin (FTy FinSig FinTables finTheory FinEff finrun famTable)
open PreFin.FTy (lit litDerivation)
open PreGenExample (Lv N)

local notation "T" => finTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.unit) (J := Two)
  (din := din) (dout := fun _ => R)
local notation "Ref" => Refinement FinEff.pure Γ₀ (Ordered.caseTheory T)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)
local notation "Valid" => OrderedLocallySmallValidity FinEff.pure (Ordered.embedTheory T)

/-- `use l p ⊑ use l' p'` exactly when `l ≤ l'` and `p = p'`. -/
theorem use_iff (l l' : Lv) (p p' : Pair2.Idx) :
    Ref (use l p) (use l' p') Ty.unit ↔ l ≤ l' ∧ p = p' :=
  ⟨use_le_proof, fun ⟨hl, e⟩ => e ▸ use_mono_proof p hl⟩

theorem use_valid_iff (l l' : Lv) (p p' : Pair2.Idx) :
    Valid (Morphism.CaseIter.derivation (dUse l p)) (Morphism.CaseIter.derivation (dUse l' p')) ↔
      l ≤ l' ∧ p = p' :=
  (PreFin.refinement_iff_valid (dUse l p) (dUse l' p')).symm.trans (use_iff _ _ _ _)

/-- **A change of the second bit is observable**, although `lo ≤ hi`. -/
theorem payload_change_snd : ¬ Ref (use .lo (pr b₀ b₀)) (use .hi (pr b₀ b₁)) Ty.unit :=
  fun h => by cases ((use_iff _ _ _ _).1 h).2

/-- **Swapping the bits is observable**, although `lo ≤ hi`. -/
theorem payload_change_swap : ¬ Ref (use .lo (pr b₀ b₁)) (use .hi (pr b₁ b₀)) Ty.unit :=
  fun h => by cases ((use_iff _ _ _ _).1 h).2

theorem payload_change_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dUse .lo (pr b₀ b₀)))
      (Morphism.CaseIter.derivation (dUse .hi (pr b₀ b₁))) :=
  fun h => payload_change_snd ((PreFin.refinement_iff_valid _ _).2 h)

/-- **A tag change is observable.** -/
theorem tag_change : ¬ Ref (use .hi (pr b₀ b₁)) (use .lo (pr b₀ b₀)) Ty.unit :=
  tag_change_proof

theorem tag_change_valid :
    ¬ Valid (Morphism.CaseIter.derivation (dUse .hi (pr b₀ b₁)))
      (Morphism.CaseIter.derivation (dUse .lo (pr b₀ b₀))) :=
  fun h => tag_change ((PreFin.refinement_iff_valid _ _).2 h)

theorem use_mono (p : Pair2.Idx) : Ref (use .lo p) (use .hi p) Ty.unit :=
  (use_iff _ _ _ _).2 ⟨show Lv.leb .lo .hi = true from rfl, rfl⟩

/-- **Lookup binds the effectful argument once**: `g((l(x), b))` is the lookup of
the bound argument in `g`'s table, derivably at `FinEff.pure`. -/
theorem callG_equiv (l : Lv) (b : Bit.Idx) :
    Equiv FinEff.pure Γ₀ Δx (callG l b)
      (.let₁ (arg l b) (FTy.look UBit (PreEnum.proj jg famTable))) R :=
  finSeq_callG l b ▸ PreFin.finSeq_equiv (dCallG l b).toHasType

/-- **The run makes the call once**: in every value-table model, `g((l(x), b))` is
the call `l(x)` followed by the table entry at `((), b)`. -/
theorem finrun_callG (tt : FinTables Unit Sig Two din (fun _ => R)) (l : Lv) (b : Bit.Idx)
    (ρ : BoundEnv (CVal Unit Sig) Δx) :
    finrun tt (dCallG l b) ρ =
      (Isotope.Semantics.InstructionModel.eval (PreFin.finModel tt) (FinSig.eprim () l : Sig) (ρ 0)
        >>= fun _ => pure (tt jg (.pair .here b))) :=
  finrun_callG_proof tt l b ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinExample
