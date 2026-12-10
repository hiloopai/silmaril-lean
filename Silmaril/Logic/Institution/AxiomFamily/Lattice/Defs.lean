module

public import Silmaril.Logic.Institution.AxiomFamily.Thms
public import Silmaril.Logic.Institution.Admission.Thms
public import Silmaril.Logic.Institution.Theory.Thms
public import Mathlib.Order.Hom.CompleteLattice

@[expose] public section

/-! # From stable axiom sets to theories and admitted models -/

namespace Silmaril.Logic.Institution.AxiomFamily

open CategoryTheory

universe u v w m n

variable {Sign : Type u} [Category.{v} Sign] (I : Sign ⥤ Room.{w, m, n}) (S : Sign)

/-- Retain the declared sentences. Evaluation preserves all unions and intersections,
including the empty ones. -/
def declarations : CompleteLatticeHom (AxiomFamily I) (Set (I.obj S).Sen) where
  toFun A := A.obj S
  map_sSup' X := Subfunctor.sSup_obj X S
  map_sInf' X := Subfunctor.sInf_obj X S

/-- The theory presented at `S`. Its joins are taken in the closed theory fiber. -/
def generatedTheory : sSupHom (AxiomFamily I) (Theory.Fiber I S) :=
  sSupHom.comp ⟨Theory.Fiber.ofAxioms, fun _ =>
    (I.obj S).closureOperator.gi.gc.l_sSup_eq_sSup_image⟩ (declarations I S).tosSupHom

/-- The pointwise semantic closures are themselves stable under sentence translation. -/
def semanticClosure : ClosureOperator (AxiomFamily I) :=
  ClosureOperator.mk'
    (fun A => ⟨fun T => (I.obj T).closure (A.obj T),
      fun σ => Presentation.Hom.mapsTo_closure ((presentation I A).map σ)⟩)
    (fun _ _ h T => (I.obj T).closure_mono (h T))
    (fun _ T => (I.obj T).subset_closure _)
    (fun _ T => ((I.obj T).closure_closure _).le)

/-- Stable families closed under semantic consequence, with the inherited inclusion order. -/
instance closedLattice : CompleteLattice (semanticClosure I).Closeds :=
  (semanticClosure I).gi.liftCompleteLattice

/-- Base models admitted by the presentation, compared in a single ambient category. -/
def admitted (A : AxiomFamily I) : Admission.Predicate (I.obj S).Mod :=
  (I.obj S).modelsOf (A.obj S)

theorem admitted_antitone : Antitone (admitted I S) :=
  fun _ _ h => (I.obj S).modelsOf_antitone (h S)

/-- Each axiom inclusion is an arrow of the admission institution's signature category. -/
def admissions : AxiomFamily I ⥤ (Admission.Predicate (I.obj S).Mod)ᵒᵖ where
  obj A := Opposite.op (admitted I S A)
  map f := (homOfLE (admitted_antitone I S f.le)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Identify objects of the full model subcategory with admitted base models. -/
def modelEquiv (A : AxiomFamily I) :
    ((institution I A).obj S).Mod ≃ ↥(admitted I S A) where
  toFun M := ⟨(forget I S A).obj M, models_axioms I S M⟩
  invFun M := model I A S M.val M.property
  left_inv _ := rfl
  right_inv _ := rfl

end Silmaril.Logic.Institution.AxiomFamily
