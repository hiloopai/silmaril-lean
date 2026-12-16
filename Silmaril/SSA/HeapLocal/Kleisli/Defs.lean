module

public import Silmaril.SSA.HeapLocal.KCoherence.Thms
public import Silmaril.SSA.HeapLocal.Complete.Defs

/-! # The separating structure on the Mathlib Kleisli category -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.KleisliTensor

open HeapSlice CategoryTheory MonoidalCategory
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool}
  {X X' Y Y' : KleisliObj A b}

/-- The pure embedding. -/
noncomputable abbrev J (A : Type) [DecidableEq A] [Infinite A] (b : Bool) :=
  Kleisli.Adjunction.toKleisli (monad A b)

abbrev obj (X Y : KleisliObj A b) := Kleisli.mk (monad A b) (tensor X.of Y.of)

noncomputable def left (X : KleisliObj A b) (g : Y ⟶ Y') : obj X Y ⟶ obj X Y' :=
  ⟨ctx X.of (arrow g)⟩

noncomputable def right (f : X ⟶ X') (Y : KleisliObj A b) : obj X Y ⟶ obj X' Y :=
  ⟨rctx (arrow f) Y.of⟩

noncomputable def both (f : X ⟶ X') (g : Y ⟶ Y') : obj X Y ⟶ obj X' Y' :=
  ⟨ktensor (arrow f) (arrow g)⟩

theorem arrow_ext {f g : X ⟶ Y} (h : arrow f = arrow g) : f = g := Kleisli.hom_ext h

theorem arrow_both (f : X ⟶ X') (g : Y ⟶ Y') : arrow (both f g) = ktensor (arrow f) (arrow g) := rfl

theorem left_map (X : KleisliObj A b) {V W : Obj A} (g : V ⟶ W) :
    left X ((J A b).map g) = (J A b).map (X.of ◁ g) :=
  arrow_ext (ctx_ret X.of g)

theorem right_map {V W : Obj A} (f : V ⟶ W) (Y : KleisliObj A b) :
    right ((J A b).map f) Y = (J A b).map (f ▷ Y.of) :=
  arrow_ext (rctx_ret f Y.of)

noncomputable abbrev assoc (X Y Z : KleisliObj A b) : obj (obj X Y) Z ≅ obj X (obj Y Z) :=
  (J A b).mapIso (α_ X.of Y.of Z.of)

noncomputable abbrev braid (X Y : KleisliObj A b) : obj X Y ≅ obj Y X :=
  (J A b).mapIso (β_ X.of Y.of)

end Silmaril.SSA.HeapLocal.KleisliTensor
