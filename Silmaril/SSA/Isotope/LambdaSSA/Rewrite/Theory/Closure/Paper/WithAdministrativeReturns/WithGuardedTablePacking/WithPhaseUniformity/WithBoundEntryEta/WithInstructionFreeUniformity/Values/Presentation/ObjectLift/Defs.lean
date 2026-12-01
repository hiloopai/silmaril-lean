module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.Thms
public import Silmaril.Semantics.Categories.Freyd.ObjectLift.Defs
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Object lift of the small chosen syntax model of a presentation

The syntax and quotient remain at their original universes. Only the objects
of the chosen value and computation categories are lifted to `Type 1`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.ObjectLift

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Semantics.Categorical (ctxObj labelObj)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe w

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)


attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
attribute [local instance] CategoryTheory.FreydCategory.ObjectLift.cartesian CategoryTheory.FreydCategory.ObjectLift.finiteCoproducts

/-- The chosen value category with `Type 1` objects. -/
abbrev Values₁ : Type 1 := ULift.{1} (Values.Presented.ValueCategory p)

/-- The computation quotient with `Type 1` objects and the original homs. -/
abbrev Computations₁ : Type 1 := ULift.{1} (Paper.Extension.Singleton.TypeCategory (p.Eqv))

/-- The original inclusion acting on the lifted objects and on the same arrows. -/
abbrev inclusion : Values₁ p ⥤ Computations₁ p :=
  CategoryTheory.FreydCategory.ObjectLift.functor (Values.Presented.inclusion p)

set_option backward.isDefEq.respectTransparency false in
/-- Interpret the original small syntax types. For sums, compare the two
categories' selected coproducts via the canonical injection-preserving isomorphism. -/
@[instance_reducible]
noncomputable def typeModel : TypeModel τ (Values₁ p) where
  obj A := .up ((Values.Presented.typeModel p).obj A)
  productIso A B := ULift.upFunctor.mapIso ((Values.Presented.typeModel p).productIso A B)
  unitIso := ULift.upFunctor.mapIso (Values.Presented.typeModel p).unitIso
  coprodIso A B :=
    let M := Values.Presented.typeModel p
    ULift.upFunctor.mapIso (M.coprodIso A B ≪≫ CategoryTheory.FreydCategory.ObjectLift.coprodIso (.up (M.obj A)) (.up (M.obj B)))
  emptyIsInitial :=
    let h := (Values.Presented.typeModel p).emptyIsInitial
    IsInitial.ofUniqueHom (fun X => h.to X.down) (fun X f => h.hom_ext f (h.to X.down))

/-- Opcode denotations are the same projected primitive returns. -/
@[instance_reducible]
def instructions : InstructionModel (inclusion p) (typeModel p) Φ where
  denote f := (Values.Presented.instructions p).denote f

/-- The Cartesian context keeps its original object under projection. -/
theorem ctxObj_down (Γ : VCtx τ) :
    (ctxObj (typeModel p) Γ).down = ctxObj (Values.Presented.typeModel p) Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg (fun X => X ⊗ (Values.Presented.typeModel p).obj A) ih

/-- The finite label coproduct is compared using the original ordered family of injections. -/
noncomputable def labelObjIso (L : LCtx τ) :
    (labelObj (typeModel p) L).down ≅ labelObj (Values.Presented.typeModel p) L :=
  let F := (ULift.equivalence (C := Values.Presented.ValueCategory p) :
    Values.Presented.ValueCategory p ≌ Values₁ p).inverse
  PreservesCoproduct.iso F (fun i : Fin L.length => (typeModel p).obj (L.get i))

/-- Compare the region hom types by projecting the lifted category and
transporting along the context and ordered label comparisons. -/
noncomputable def regionHomEquiv (Γ : VCtx τ) (L : LCtx τ) :
    ((inclusion p).obj (ctxObj (typeModel p) Γ) ⟶
      (inclusion p).obj (labelObj (typeModel p) L)) ≃
    ((Values.Presented.inclusion p).obj (ctxObj (Values.Presented.typeModel p) Γ) ⟶
      (Values.Presented.inclusion p).obj (labelObj (Values.Presented.typeModel p) L)) :=
  let F := Values.Presented.inclusion p
  let source := F.mapIso (eqToIso (ctxObj_down p Γ))
  let target := F.mapIso (labelObjIso p L)
  Iso.homCongr (C := Paper.Extension.Singleton.TypeCategory (p.Eqv))
    source target

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.ObjectLift
