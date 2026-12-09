module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Braiding.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Premonoidal.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Braiding

/-! # The native braiding in the LetCase syntactic category

On the native LetCase syntactic category (one-variable terms modulo repaired
`AbortEquiv`), LetCase syntax only:

- `braiding X Y : X ⊗ Y ≅ Y ⊗ X` has the pure swap `let₂ x (pair x₀ x₁)` as
  both hom and inverse, so it is self-inverse (`braiding_symmetry`).
- `braiding_naturality_left`, `braiding_naturality_right`: naturality in each
  argument separately, for arbitrary (possibly effectful) arrows. The arrow
  runs once on a variable slot on both sides; no interchange of two arbitrary
  arrows is used.
- `braiding_hexagon_forward`, `braiding_hexagon_reverse`: both hexagons, by
  normalizing closed pure structural terms.
- `braiding_central`: the swap is pure, so it is central (`isCentral_of_pure`).
- `symmetricPremonoidalCategory`: the checked `SymmetricPremonoidalCategory`
  instance required by the direct distributive Freyd model.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.PremonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (Refinement Tm)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem swap_swap {X Y : τ} :
    LocallyNameless.Equiv pe Γ₀ (.snoc .nil (product X Y))
      (.let₁ (swapTm (Φ := Φ)) (Tm.underBinder swapTm)) (.bv 0) (product X Y) :=
  BraidingProofs.swap_swap pe

/-- `X ⊗ Y ≅ Y ⊗ X`, by the pure swap in both directions. -/
@[expose] def braiding (X Y : Obj τ Φ pe) : X ⊗ Y ≅ Y ⊗ X where
  hom := Quotient.mk _ ⟨swapTm, swapTm_hasType⟩
  inv := Quotient.mk _ ⟨swapTm, swapTm_hasType⟩
  hom_inv_id := Quotient.sound (Refinement.equiv (swap_swap pe))
  inv_hom_id := Quotient.sound (Refinement.equiv (swap_swap pe))

theorem braiding_symmetry (X Y : Obj τ Φ pe) :
    (braiding pe X Y).hom ≫ (braiding pe Y X).hom = 𝟙 (X ⊗ Y) :=
  (braiding pe X Y).hom_inv_id

/-- **Braiding naturality in the left argument.** -/
theorem braiding_naturality_left {X Y : Obj τ Φ pe} (f : X ⟶ Y) (Z : Obj τ Φ pe) :
    f ▷ Z ≫ (braiding pe Y Z).hom = (braiding pe X Z).hom ≫ Z ◁ f :=
  Quotient.inductionOn f fun a =>
    Quotient.sound (Refinement.equiv (BraidingProofs.swap_natural_left pe a.2))

/-- **Braiding naturality in the right argument.** -/
theorem braiding_naturality_right (X : Obj τ Φ pe) {Y Z : Obj τ Φ pe} (f : Y ⟶ Z) :
    X ◁ f ≫ (braiding pe X Z).hom = (braiding pe X Y).hom ≫ f ▷ X :=
  Quotient.inductionOn f fun a =>
    Quotient.sound (Refinement.equiv (BraidingProofs.swap_natural_right pe a.2))

theorem braiding_hexagon_forward (X Y Z : Obj τ Φ pe) :
    (α_ X Y Z).hom ≫ (braiding pe X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braiding pe X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braiding pe X Z).hom := by
  have tail : (braiding pe X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      Quotient.mk _ ⟨_, BraidingProofs.hexFwdTail_hasType⟩ :=
    Quotient.sound (Refinement.equiv (BraidingProofs.hex_fwd_tail pe))
  have tail' : (α_ Y X Z).hom ≫ Y ◁ (braiding pe X Z).hom =
      Quotient.mk _ ⟨_, BraidingProofs.hexFwdTail'_hasType⟩ :=
    Quotient.sound (Refinement.equiv (BraidingProofs.hex_fwd_tail' pe))
  rw [tail, tail']
  exact Quotient.sound (Refinement.equiv
    ((BraidingProofs.hex_fwd_left pe).trans (BraidingProofs.hex_fwd_right pe).symm))

theorem braiding_hexagon_reverse (X Y Z : Obj τ Φ pe) :
    (α_ X Y Z).inv ≫ (braiding pe (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (braiding pe Y Z).hom ≫ (α_ X Z Y).inv ≫ (braiding pe X Z).hom ▷ Y := by
  have tail : (braiding pe (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      Quotient.mk _ ⟨_, BraidingProofs.hexRevTail_hasType⟩ :=
    Quotient.sound (Refinement.equiv (BraidingProofs.hex_rev_tail pe))
  have tail' : (α_ X Z Y).inv ≫ (braiding pe X Z).hom ▷ Y =
      Quotient.mk _ ⟨_, BraidingProofs.hexRevTail'_hasType⟩ :=
    Quotient.sound (Refinement.equiv (BraidingProofs.hex_rev_tail' pe))
  rw [tail, tail']
  exact Quotient.sound (Refinement.equiv
    ((BraidingProofs.hex_rev_left pe).trans (BraidingProofs.hex_rev_right pe).symm))

theorem braiding_central (X Y : Obj τ Φ pe) : IsCentral (braiding pe X Y).hom :=
  isCentral_of_pure pe swapTm_hasType (swapTm_pure pe)

/-- **The native LetCase syntactic category is symmetric premonoidal.** -/
instance symmetricPremonoidalCategory : SymmetricPremonoidalCategory (Obj τ Φ pe) where
  braiding := braiding pe
  naturality_left := braiding_naturality_left pe
  naturality_right := braiding_naturality_right pe
  hexagon_forward := braiding_hexagon_forward pe
  hexagon_reverse := braiding_hexagon_reverse pe
  braiding_central := braiding_central pe
  symmetry := braiding_symmetry pe

end Silmaril.Isotope.LetCase.Syntactic
