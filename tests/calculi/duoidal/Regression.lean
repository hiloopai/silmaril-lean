module

import Silmaril.Calculi.Duoidal.Thms

/-! Kernel regressions for the public duoidal calculus interface. -/

namespace DuoidalRegression

open Silmaril.Calculi.Duoidal
open scoped Silmaril.Calculi.Duoidal
open Obj (I)
open Term (chi delta leftUnitor leftUnitorInv)

private abbrev boolCategory : Category Bool where
  Hom A B := PLift (A ≤ B)
  id A := ⟨Bool.le_refl A⟩
  comp f g := ⟨Bool.le_trans f.down g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _

private def isoOfEq {A B : Bool} (h : A = B) : Iso boolCategory A B := by
  cases h
  exact ⟨boolCategory.id A, boolCategory.id A, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- A monotone Boolean tensor with strict associativity and unit laws on objects. -/
private def boolMonoidal (tensor : Bool → Bool → Bool) (unit : Bool)
    (mono : ∀ A B C D, A ≤ B → C ≤ D → tensor A C ≤ tensor B D)
    (assoc : ∀ A B C, tensor (tensor A B) C = tensor A (tensor B C))
    (leftUnit : ∀ A, tensor unit A = A) (rightUnit : ∀ A, tensor A unit = A) :
    Monoidal boolCategory where
  obj := tensor
  unit := unit
  map f g := ⟨mono _ _ _ _ f.down g.down⟩
  map_id _ _ := Subsingleton.elim _ _
  map_comp _ _ _ _ := Subsingleton.elim _ _
  assoc A B C := isoOfEq (assoc A B C)
  leftUnitor A := isoOfEq (leftUnit A)
  rightUnitor A := isoOfEq (rightUnit A)
  assoc_natural _ _ _ := Subsingleton.elim _ _
  leftUnitor_natural _ := Subsingleton.elim _ _
  rightUnitor_natural _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _

private def seq : Monoidal boolCategory :=
  boolMonoidal Bool.or false (by decide) Bool.or_assoc Bool.false_or Bool.or_false

private def par : Monoidal boolCategory :=
  boolMonoidal Bool.and true (by decide) Bool.and_assoc Bool.true_and Bool.and_true

private theorem interchange_le :
    ∀ A B C D : Bool, ((A && B) || (C && D)) ≤ ((A || C) && (B || D)) := by decide

private def boolDuoidal : DuoidalCoherence boolCategory seq par where
  chi A B C D := ⟨interchange_le A B C D⟩
  mu := ⟨by decide⟩
  delta := ⟨by decide⟩
  u := ⟨by decide⟩
  chi_natural _ _ _ _ := Subsingleton.elim _ _
  chi_assoc _ _ _ _ _ _ := Subsingleton.elim _ _
  chi_leftUnit _ _ := Subsingleton.elim _ _
  chi_rightUnit _ _ := Subsingleton.elim _ _
  mu_assoc := Subsingleton.elim _ _
  mu_leftUnit := Subsingleton.elim _ _
  mu_rightUnit := Subsingleton.elim _ _
  par_assoc_binary _ _ _ _ _ _ := Subsingleton.elim _ _
  par_assoc_nullary := Subsingleton.elim _ _
  par_leftUnitor_binary _ _ := Subsingleton.elim _ _
  par_leftUnitor_nullary := Subsingleton.elim _ _
  par_rightUnitor_binary _ _ := Subsingleton.elim _ _
  par_rightUnitor_nullary := Subsingleton.elim _ _

/-- The hom order is equality of proofs within each thin hom. -/
private def boolModel : PosModel Bool where
  category := boolCategory
  seq := seq
  par := par
  duoidal := boolDuoidal
  le := Eq
  le_refl := Eq.refl
  le_trans := Eq.trans
  le_antisymm h _ := h
  comp_mono _ _ := Subsingleton.elim _ _
  seq_mono _ _ := Subsingleton.elim _ _
  par_mono _ _ := Subsingleton.elim _ _

private def boolChi : boolModel.category.Hom false true :=
  boolModel.duoidal.chi true false false true

private theorem noReverseArrow : ¬ Nonempty (boolModel.category.Hom true false) :=
  fun ⟨h⟩ => (by decide : ¬ (true ≤ false)) h.down

private theorem noChiInverse :
    ¬ ∃ inv : boolModel.category.Hom true false,
      boolModel.category.comp boolChi inv = boolModel.category.id false ∧
      boolModel.category.comp inv boolChi = boolModel.category.id true :=
  fun ⟨inv, _⟩ => noReverseArrow ⟨inv⟩

private abbrev low : Obj Bool := .atom false
private abbrev high : Obj Bool := .atom true

private inductive Generator : Obj Bool → Obj Bool → Type where
  | first : Generator low high
  | second : Generator low high

private def sig : Signature where
  Atom := Bool
  Arrow := Generator

private def interpret : Interpretation sig boolModel.toModel where
  atom := id
  arrow g := by cases g <;> exact ⟨by decide⟩

private def chiTerm : Term sig ((high ⊗ low) ⋆ (low ⊗ high)) ((high ⋆ low) ⊗ (low ⋆ high)) :=
  chi (S := sig) high low low high

private theorem eval_chiTerm : interpret.eval chiTerm = boolChi := rfl

private theorem noReverseTerm :
    ¬ Nonempty (Term sig ((high ⋆ low) ⊗ (low ⋆ high)) ((high ⊗ low) ⋆ (low ⊗ high))) :=
  fun ⟨t⟩ => noReverseArrow ⟨interpret.eval t⟩

/-- The interchange left-unit diagram followed by the inverse sequential unitor
simplifies to the identity by composition congruence and unitor cancellation. -/
private theorem chi_leftUnit_then_inverse (A B : Obj sig.Atom) :
    Eqv (Context.empty sig)
      (((delta ⋆ₘ Term.id (A ⊗ B)) ≫ chi I I A B ≫
        (leftUnitor .seq A ⊗ₘ leftUnitor .seq B)) ≫ leftUnitorInv .seq (A ⊗ B))
      (Term.id (I ⋆ (A ⊗ B))) :=
  .trans (.comp (.chi_leftUnit A B) (.refl _)) (.leftUnitor_hom_inv .seq (A ⊗ B))

private theorem chi_leftUnit_then_inverse_eval (A B : Obj sig.Atom) :
    interpret.eval (((delta ⋆ₘ Term.id (A ⊗ B)) ≫ chi I I A B ≫
      (leftUnitor .seq A ⊗ₘ leftUnitor .seq B)) ≫ leftUnitorInv .seq (A ⊗ B)) =
      interpret.eval (Term.id (I ⋆ (A ⊗ B))) :=
  (chi_leftUnit_then_inverse A B).sound interpret interpret.satisfiesEquations_empty

private def first : Term sig low high := .gen Generator.first
private def second : Term sig low high := .gen Generator.second

private inductive RefinementPremise : {A B : Obj sig.Atom} → Term sig A B → Term sig A B → Prop where
  | declared : RefinementPremise first second

private def context : Context sig where
  equation := fun _ _ => False
  refinement := RefinementPremise

private theorem context_valid : Satisfies boolModel interpret context where
  equations h := False.elim h
  refinements _ := Subsingleton.elim _ _

/-- Propagate the generator premise through parallel tensor, sequential tensor,
and postcomposition with interchange. Then apply interchange naturality. -/
private theorem refinement_under_chi (B C D : Obj sig.Atom) :
    Refines context
      (((first ⊗ₘ Term.id B) ⋆ₘ (Term.id C ⊗ₘ Term.id D)) ≫ chi high B C D)
      (chi low B C D ≫ ((second ⋆ₘ Term.id C) ⊗ₘ (Term.id B ⋆ₘ Term.id D))) := by
  have h : Refines context first second := .premise RefinementPremise.declared
  exact .trans
    (.comp (.tensor .seq (.tensor .par h (.refl context _)) (.refl context _)) (.refl context _))
    (.of_eqv (.chi_natural second (Term.id B) (Term.id C) (Term.id D)))

private theorem refinement_under_chi_eval (B C D : Obj sig.Atom) :
    boolModel.le
      (interpret.eval (((first ⊗ₘ Term.id B) ⋆ₘ (Term.id C ⊗ₘ Term.id D)) ≫ chi high B C D))
      (interpret.eval (chi low B C D ≫ ((second ⋆ₘ Term.id C) ⊗ₘ (Term.id B ⋆ₘ Term.id D)))) :=
  (refinement_under_chi B C D).sound boolModel interpret context_valid

/-! The public theorem audit follows dependencies through the soundness proofs.
The regression audit also checks the concrete model and interpretation. -/

/-- info: 'Silmaril.Calculi.Duoidal.Refines.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.refl

/-- info: 'Silmaril.Calculi.Duoidal.Interpretation.satisfiesEquations_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Interpretation.satisfiesEquations_empty

/-- info: 'Silmaril.Calculi.Duoidal.Satisfies.empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Satisfies.empty

/-- info: 'Silmaril.Calculi.Duoidal.Eqv.sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Eqv.sound

/-- info: 'Silmaril.Calculi.Duoidal.Refines.sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.sound

/-- info: 'Silmaril.Calculi.Duoidal.Refines.sound_antisymm' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.sound_antisymm

/-- DuoidalRegression.boolModel' does not depend on any axioms -/
#guard_msgs (substring := true) in
#print axioms boolModel

/-- DuoidalRegression.eval_chiTerm' does not depend on any axioms -/
#guard_msgs (substring := true) in
#print axioms eval_chiTerm

/-- DuoidalRegression.noReverseArrow' does not depend on any axioms -/
#guard_msgs (substring := true) in
#print axioms noReverseArrow

/-- DuoidalRegression.noChiInverse' does not depend on any axioms -/
#guard_msgs (substring := true) in
#print axioms noChiInverse

/-- DuoidalRegression.noReverseTerm' does not depend on any axioms -/
#guard_msgs (substring := true) in
#print axioms noReverseTerm

/-- DuoidalRegression.chi_leftUnit_then_inverse_eval' does not depend on any axioms -/
#guard_msgs (substring := true) in
#print axioms chi_leftUnit_then_inverse_eval

/-- DuoidalRegression.refinement_under_chi_eval' does not depend on any axioms -/
#guard_msgs (substring := true) in
#print axioms refinement_under_chi_eval

end DuoidalRegression
