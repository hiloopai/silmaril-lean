module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Bool.Basic
import Silmaril.Semantics.Categories.Duoidal.Thms

/-! The two-element chain with join as the sequential tensor and meet as the
parallel tensor. The two units differ, and interchange is sometimes strict. -/

namespace Silmaril.Proofs.Semantics.Categories.Duoidal

open CategoryTheory Silmaril.Semantics.Categories.Duoidal

private abbrev boolMonoidal (op : Bool → Bool → Bool) (unit : Bool)
    (mono : ∀ {a a' b b' : Bool}, a ≤ a' → b ≤ b' → op a b ≤ op a' b')
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (leftUnit : ∀ a, op unit a = a) (rightUnit : ∀ a, op a unit = a) : MonoidalCategory Bool := by
  refine
    { tensorObj := op
      tensorUnit := unit
      whiskerLeft _ _ _ f := homOfLE (mono le_rfl (leOfHom f))
      whiskerRight f _ := homOfLE (mono (leOfHom f) le_rfl)
      tensorHom f g := homOfLE (mono (leOfHom f) (leOfHom g))
      associator a b c := eqToIso (assoc a b c)
      leftUnitor a := eqToIso (leftUnit a)
      rightUnitor a := eqToIso (rightUnit a)
      tensorHom_def := ?_
      id_tensorHom_id := ?_
      tensorHom_comp_tensorHom := ?_
      whiskerLeft_id := ?_
      id_whiskerRight := ?_
      associator_naturality := ?_
      leftUnitor_naturality := ?_
      rightUnitor_naturality := ?_
      pentagon := ?_
      triangle := ?_ }
  all_goals
    intros
    exact Subsingleton.elim _ _

private abbrev seq : MonoidalCategory Bool :=
  boolMonoidal (· || ·) false (by decide +revert) Bool.or_assoc
    Bool.false_or Bool.or_false

private abbrev par : MonoidalCategory Bool :=
  boolMonoidal (· && ·) true (by decide +revert) Bool.and_assoc
    Bool.true_and Bool.and_true

private def duoidal : Structure seq par :=
  Structure.ofThin seq par
    (fun a b x y => homOfLE (show ((a && b) || (x && y)) ≤ ((a || x) && (b || y)) by
      decide +revert))
    (homOfLE (show true ≤ true from le_rfl))
    (homOfLE (show false ≤ false from le_rfl))
    (homOfLE (show false ≤ true by decide))

-- This component goes from false to true, which has no reverse arrow.
example : ¬ IsIso (duoidal.χ true false false true) := by
  intro h
  let _ := h
  exact (by decide : ¬ true ≤ false) (leOfHom (inv (duoidal.χ true false false true)))

local instance (a b : Bool) : PartialOrder (a ⟶ b) where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

example : Pos seq par := Pos.ofThin seq par

end Silmaril.Proofs.Semantics.Categories.Duoidal
