module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Unitors.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Whisker.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Unitors

/-! # Native unitors in the LetCase syntactic category

On the native LetCase syntactic category (one-variable terms modulo repaired
`AbortEquiv`), LetCase syntax only:

- `leftUnitor X : unit ⊗ X ≅ X` has hom `let₂ x x₀` and inverse
  `pair () x`. `rightUnitor X : X ⊗ unit ≅ X` has hom `let₂ x x₁` and inverse
  `pair x ()`. The inverse laws use `letBeta`, `pairBeta`, `pairEta`, `letEta`,
  `bindLetPair`, and the fact that a pure unit-typed term is `()` (`unitEta`
  and `letBeta`).
- `leftUnitor_naturality`, `rightUnitor_naturality`: naturality against left
  and right whiskering, for arbitrary (possibly effectful) arrows.

The associator, its naturality, the triangle and the pentagon are in
`LetCase.Syntactic.Associator`. Centrality and the `PremonoidalCategory`
instance are in `LetCase.Syntactic.Premonoidal`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (Refinement Tm)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

theorem unitL_unitLInv {X : τ} :
    Eqv pe Γ₀ (.snoc .nil X) (.let₁ (unitL (Φ := Φ)) (Tm.underBinder unitLInv)) (.bv 0) X :=
  UnitorProofs.unitL_unitLInv pe

theorem unitLInv_unitL {X : τ} :
    Eqv pe Γ₀ (.snoc .nil (product unit X)) (.let₁ (unitLInv (Φ := Φ)) (Tm.underBinder unitL))
      (.bv 0) (product unit X) :=
  UnitorProofs.unitLInv_unitL pe

theorem unitR_unitRInv {X : τ} :
    Eqv pe Γ₀ (.snoc .nil X) (.let₁ (unitR (Φ := Φ)) (Tm.underBinder unitRInv)) (.bv 0) X :=
  UnitorProofs.unitR_unitRInv pe

theorem unitRInv_unitR {X : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X unit)) (.let₁ (unitRInv (Φ := Φ)) (Tm.underBinder unitR))
      (.bv 0) (product X unit) :=
  UnitorProofs.unitRInv_unitR pe

/-- The unit object. -/
@[expose] def unitObj : Obj τ Φ pe := ⟨unit⟩

/-- `unit ⊗ X ≅ X`. -/
@[expose] def leftUnitor (X : Obj τ Φ pe) : tensorObj pe (unitObj pe) X ≅ X where
  hom := Quotient.mk _ ⟨unitLInv, unitLInv_hasType⟩
  inv := Quotient.mk _ ⟨unitL, unitL_hasType⟩
  hom_inv_id := Quotient.sound (Refinement.equiv (unitLInv_unitL pe))
  inv_hom_id := Quotient.sound (Refinement.equiv (unitL_unitLInv pe))

/-- `X ⊗ unit ≅ X`. -/
@[expose] def rightUnitor (X : Obj τ Φ pe) : tensorObj pe X (unitObj pe) ≅ X where
  hom := Quotient.mk _ ⟨unitRInv, unitRInv_hasType⟩
  inv := Quotient.mk _ ⟨unitR, unitR_hasType⟩
  hom_inv_id := Quotient.sound (Refinement.equiv (unitRInv_unitR pe))
  inv_hom_id := Quotient.sound (Refinement.equiv (unitR_unitRInv pe))

theorem leftUnitor_inv_naturality {X Y : Obj τ Φ pe} (f : X ⟶ Y) :
    f ≫ (leftUnitor pe Y).inv = (leftUnitor pe X).inv ≫ whiskerLeftHom pe (unitObj pe) f :=
  Quotient.inductionOn f fun a =>
    (Quotient.sound (Refinement.equiv (UnitorProofs.unitL_natural pe a.2))).symm

theorem rightUnitor_inv_naturality {X Y : Obj τ Φ pe} (f : X ⟶ Y) :
    f ≫ (rightUnitor pe Y).inv = (rightUnitor pe X).inv ≫ whiskerRightHom pe f (unitObj pe) :=
  Quotient.inductionOn f fun a =>
    (Quotient.sound (Refinement.equiv (UnitorProofs.unitR_natural pe a.2))).symm

/-- **Naturality of the left unitor.** -/
theorem leftUnitor_naturality {X Y : Obj τ Φ pe} (f : X ⟶ Y) :
    whiskerLeftHom pe (unitObj pe) f ≫ (leftUnitor pe Y).hom = (leftUnitor pe X).hom ≫ f := by
  apply (cancel_epi (leftUnitor pe X).inv).1
  rw [← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]

/-- **Naturality of the right unitor.** -/
theorem rightUnitor_naturality {X Y : Obj τ Φ pe} (f : X ⟶ Y) :
    whiskerRightHom pe f (unitObj pe) ≫ (rightUnitor pe Y).hom = (rightUnitor pe X).hom ≫ f := by
  apply (cancel_epi (rightUnitor pe X).inv).1
  rw [← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]

end Silmaril.Isotope.LetCase.Syntactic
