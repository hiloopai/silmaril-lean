module

public import Silmaril.SSA.HeapAccessible.Colimit.Thms

import Silmaril.Proofs.SSA.HeapAccessible.Support

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
variable {A H J : Type} [Nominal A H] [SmallCategory J] (F : J ⥤ Family A H)
variable [IsFiltered J] [DecidableEq A] [Infinite A] {i : J}

/-- An element reaches its colimit's least support at some stage. -/
theorem reaches_support (x : F.obj i) :
    ∃ (j : J) (f : i ⟶ j), supp (𝔸 := A) (F.map f x) = supp (put F i x) :=
  Proofs.reaches_support F x

/-- Equality modulo restriction is witnessed at a single stage. -/
theorem restriction_lifts (B C : Finset A) (x y : F.obj i)
    (h : Res.mk B (put F i x) = Res.mk C (put F i y)) :
    ∃ (k : J) (f : i ⟶ k), Res.mk B (F.map f x) = Res.mk C (F.map f y) :=
  Proofs.restriction_lifts F B C x y h

end Silmaril.SSA.HeapAccessible
