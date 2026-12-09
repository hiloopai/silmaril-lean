module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Associator.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Unitors.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Associator

/-! # The native associator in the LetCase syntactic category

On the native LetCase syntactic category (one-variable terms modulo repaired
`AbortEquiv`), LetCase syntax only:

- `associator X Y Z : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`. The hom is the pure
  structural term `let₂ x (let₂ x₁ (pair x₁ (pair x₀ x₂)))` and the inverse is
  `let₂ x (let₂ x₀ (pair (pair x₃ x₁) x₀))`. The inverse laws use `letBeta`
  for pure terms, `bindPair`, `bindLetPair`, `pairBeta` and `pairEta`. No
  iteration or new syntax axioms are involved.
- `associator_naturality_left`, `associator_naturality_middle`,
  `associator_naturality_right`: naturality in each argument separately, for
  arbitrary (possibly effectful) arrows, against the native whiskerings. No
  interchange of two arbitrary arrows is used or claimed.
- `triangle` and `pentagon`: the coherence equations.

The proofs normalize both sides of each equation to the same nested
destructuring of the input variables. A structural map is pushed past
destructurings (`bindLetPair`), pure pairs are substituted (`letBeta`, then
`pairBeta`), and the effectful arrow is run on a variable projection. No step
commutes an effect past another computation.

Centrality and the `PremonoidalCategory` instance are in
`LetCase.Syntactic.Premonoidal`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (Refinement Tm)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

theorem assoc_assocInv {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder assocInvTm)) (.bv 0) (product (product X Y) Z) :=
  AssociatorProofs.assoc_assocInv pe

theorem assocInv_assoc {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X (product Y Z)))
      (.let₁ (assocInvTm (Φ := Φ)) (Tm.underBinder assocTm)) (.bv 0) (product X (product Y Z)) :=
  AssociatorProofs.assocInv_assoc pe

/-- `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`. -/
@[expose] def associator (X Y Z : Obj τ Φ pe) :
    tensorObj pe (tensorObj pe X Y) Z ≅ tensorObj pe X (tensorObj pe Y Z) where
  hom := Quotient.mk _ ⟨assocTm, assocTm_hasType⟩
  inv := Quotient.mk _ ⟨assocInvTm, assocInvTm_hasType⟩
  hom_inv_id := Quotient.sound (Refinement.equiv (assoc_assocInv pe))
  inv_hom_id := Quotient.sound (Refinement.equiv (assocInv_assoc pe))

/-- **Associator naturality in the left argument.** -/
theorem associator_naturality_left {X X' : Obj τ Φ pe} (f : X ⟶ X') (Y Z : Obj τ Φ pe) :
    whiskerRightHom pe (whiskerRightHom pe f Y) Z ≫ (associator pe X' Y Z).hom =
      (associator pe X Y Z).hom ≫ whiskerRightHom pe f (tensorObj pe Y Z) :=
  Quotient.inductionOn f fun a =>
    Quotient.sound (Refinement.equiv (AssociatorProofs.assoc_natural_left pe a.2))

/-- **Associator naturality in the middle argument.** -/
theorem associator_naturality_middle (X : Obj τ Φ pe) {Y Y' : Obj τ Φ pe} (f : Y ⟶ Y')
    (Z : Obj τ Φ pe) :
    whiskerRightHom pe (whiskerLeftHom pe X f) Z ≫ (associator pe X Y' Z).hom =
      (associator pe X Y Z).hom ≫ whiskerLeftHom pe X (whiskerRightHom pe f Z) :=
  Quotient.inductionOn f fun a =>
    Quotient.sound (Refinement.equiv (AssociatorProofs.assoc_natural_middle pe a.2))

theorem associator_inv_naturality_right (X Y : Obj τ Φ pe) {Z Z' : Obj τ Φ pe} (f : Z ⟶ Z') :
    whiskerLeftHom pe X (whiskerLeftHom pe Y f) ≫ (associator pe X Y Z').inv =
      (associator pe X Y Z).inv ≫ whiskerLeftHom pe (tensorObj pe X Y) f :=
  Quotient.inductionOn f fun a =>
    Quotient.sound (Refinement.equiv (AssociatorProofs.assocInv_natural_right pe a.2))

/-- **Associator naturality in the right argument.** -/
theorem associator_naturality_right (X Y : Obj τ Φ pe) {Z Z' : Obj τ Φ pe} (f : Z ⟶ Z') :
    whiskerLeftHom pe (tensorObj pe X Y) f ≫ (associator pe X Y Z').hom =
      (associator pe X Y Z).hom ≫ whiskerLeftHom pe X (whiskerLeftHom pe Y f) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← associator_inv_naturality_right, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **The triangle identity.** -/
theorem triangle (X Y : Obj τ Φ pe) :
    (associator pe X (unitObj pe) Y).hom ≫ whiskerLeftHom pe X (leftUnitor pe Y).hom =
      whiskerRightHom pe (rightUnitor pe X).hom Y :=
  Quotient.sound (Refinement.equiv (AssociatorProofs.triangle pe))

/-- **The pentagon identity.** -/
theorem pentagon (W X Y Z : Obj τ Φ pe) :
    whiskerRightHom pe (associator pe W X Y).hom Z ≫
        (associator pe W (tensorObj pe X Y) Z).hom ≫
          whiskerLeftHom pe W (associator pe X Y Z).hom =
      (associator pe (tensorObj pe W X) Y Z).hom ≫
        (associator pe W X (tensorObj pe Y Z)).hom := by
  have tail : (associator pe W (tensorObj pe X Y) Z).hom ≫
      whiskerLeftHom pe W (associator pe X Y Z).hom =
        Quotient.mk _ ⟨_, AssociatorProofs.pentagonTail_hasType⟩ :=
    Quotient.sound (Refinement.equiv (AssociatorProofs.pentagon_tail pe))
  rw [tail]
  exact Quotient.sound (Refinement.equiv
    ((AssociatorProofs.pentagon_left pe).trans (AssociatorProofs.pentagon_right pe).symm))

end Silmaril.Isotope.LetCase.Syntactic
