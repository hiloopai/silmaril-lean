module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Bool.Basic
import Silmaril.Calculi.Duoidal.Categorical.Defs
import Silmaril.Calculi.Duoidal.Thms

/-! Interpret the calculus in the two-element chain with sequential join and
parallel meet. Interchange can go strictly from `false` to `true`. -/

namespace Silmaril.Proofs.Calculi.Duoidal.Categorical

open CategoryTheory
open Silmaril.Calculi.Duoidal
open Silmaril.Semantics.Categories.Duoidal (Structure Pos)
open scoped Silmaril.Calculi.Duoidal

universe u v

-- The categorical core's Boolean fixture is private to its regression.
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
      triangle := ?_ } <;> intros <;> exact Subsingleton.elim _ _

private abbrev seq : MonoidalCategory Bool :=
  boolMonoidal (· || ·) false (by decide +revert) Bool.or_assoc Bool.false_or Bool.or_false

private abbrev par : MonoidalCategory Bool :=
  boolMonoidal (· && ·) true (by decide +revert) Bool.and_assoc Bool.true_and Bool.and_true

private def duoidal : Structure seq par :=
  Structure.ofThin seq par
    (fun a b x y => homOfLE (show ((a && b) || (x && y)) ≤ ((a || x) && (b || y)) by
      decide +revert))
    (homOfLE (show true ≤ true from le_rfl))
    (homOfLE (show false ≤ false from le_rfl))
    (homOfLE (show false ≤ true by decide))

local instance (a b : Bool) : PartialOrder (a ⟶ b) where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private def boolModel : PosModel Bool := Categorical.posModel duoidal (Pos.ofThin seq par)

private abbrev sig : Signature where
  Atom := Bool
  Arrow _ _ := PEmpty

private def interpret : Interpretation sig boolModel.toModel where
  atom := id
  arrow g := g.elim

private abbrev low : Obj Bool := .atom false
private abbrev high : Obj Bool := .atom true
private abbrev source : Obj Bool := (high ⊗ low) ⋆ (low ⊗ high)
private abbrev target : Obj Bool := (high ⋆ low) ⊗ (low ⋆ high)

private def chiTerm : Term sig source target := Term.chi (S := sig) high low low high

private theorem eval_chi : interpret.eval chiTerm = duoidal.χ true false false true := rfl

private theorem no_reverse_term : ¬ Nonempty (Term sig target source) := by
  rintro ⟨t⟩
  exact (by decide : ¬ true ≤ false) (leOfHom (interpret.eval t))

private theorem chi_leftUnit_refinement (A B : Obj sig.Atom) :
    boolModel.le
      (interpret.eval ((Term.delta ⋆ₘ Term.id (A ⊗ B)) ≫ Term.chi Obj.I Obj.I A B ≫
        (Term.leftUnitor .seq A ⊗ₘ Term.leftUnitor .seq B)))
      (interpret.eval (Term.leftUnitor .seq (A ⊗ B))) :=
  Refines.sound boolModel interpret (Satisfies.empty boolModel interpret)
    (.of_eqv (.chi_leftUnit A B))

-- The public adapter uses the ambient hom order even without thinness.
private theorem posModel_le {C : Type u} [CategoryTheory.Category.{v} C]
    [∀ X Y : C, PartialOrder (X ⟶ Y)]
    {seq par : MonoidalCategory C} (D : Structure seq par) (P : Pos seq par)
    {X Y : C} (f g : X ⟶ Y) : (Categorical.posModel D P).le f g ↔ f ≤ g := Iff.rfl

end Silmaril.Proofs.Calculi.Duoidal.Categorical
