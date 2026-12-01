module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Thms
public import Silmaril.Semantics.Categories.Freyd.ObjectLift.Defs
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Object lift of the small chosen syntax model

The syntax and quotient remain at their original universes. Only the objects
of the chosen value and computation categories are lifted to `Type 1`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Semantics.Categorical (ctxObj labelObj)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe w

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
attribute [local instance] CategoryTheory.FreydCategory.ObjectLift.cartesian CategoryTheory.FreydCategory.ObjectLift.finiteCoproducts

/-- The chosen value category with `Type 1` objects. -/
abbrev Values₁ : Type 1 := ULift.{1} (Values.Presented.ValueCategory P)

/-- The computation quotient with `Type 1` objects and the original homs. -/
abbrev Computations₁ : Type 1 := ULift.{1} (Paper.Extension.Singleton.TypeCategory (Eqv (τ := τ) (Φ := Φ) pe))

/-- The original inclusion acting on the lifted objects and on the same arrows. -/
abbrev inclusion : Values₁ (τ := τ) (Φ := Φ) pe ⥤ Computations₁ (τ := τ) (Φ := Φ) pe :=
  CategoryTheory.FreydCategory.ObjectLift.functor (Values.Presented.inclusion P)

set_option backward.isDefEq.respectTransparency false in
/-- Interpret the original small syntax types. For sums, compare the two
categories' selected coproducts via the canonical injection-preserving isomorphism. -/
@[instance_reducible]
noncomputable def typeModel : TypeModel τ (Values₁ (τ := τ) (Φ := Φ) pe) where
  obj A := .up ((Values.Presented.typeModel P).obj A)
  productIso A B := ULift.upFunctor.mapIso ((Values.Presented.typeModel P).productIso A B)
  unitIso := ULift.upFunctor.mapIso (Values.Presented.typeModel P).unitIso
  coprodIso A B :=
    let M := Values.Presented.typeModel P
    ULift.upFunctor.mapIso (M.coprodIso A B ≪≫ CategoryTheory.FreydCategory.ObjectLift.coprodIso (.up (M.obj A)) (.up (M.obj B)))
  emptyIsInitial :=
    let h := (Values.Presented.typeModel P).emptyIsInitial
    IsInitial.ofUniqueHom (fun X => h.to X.down) (fun X f => h.hom_ext f (h.to X.down))

/-- Opcode denotations are the same projected primitive returns. -/
@[instance_reducible]
def instructions : InstructionModel (inclusion (τ := τ) (Φ := Φ) pe) (typeModel pe) Φ where
  denote f := (Values.Presented.instructions P).denote f

/-- The Cartesian context keeps its original object under projection. -/
theorem ctxObj_down (Γ : VCtx τ) :
    (ctxObj (typeModel (Φ := Φ) pe) Γ).down = ctxObj (Values.Presented.typeModel P) Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg (fun X => X ⊗ (Values.Presented.typeModel P).obj A) ih

/-- The finite label coproduct is compared using the original ordered family of injections. -/
noncomputable def labelObjIso (L : LCtx τ) :
    (labelObj (typeModel (Φ := Φ) pe) L).down ≅ labelObj (Values.Presented.typeModel P) L :=
  let F := (ULift.equivalence (C := Values.Presented.ValueCategory P) :
    Values.Presented.ValueCategory P ≌ Values₁ (τ := τ) (Φ := Φ) pe).inverse
  PreservesCoproduct.iso F (fun i : Fin L.length => (typeModel (Φ := Φ) pe).obj (L.get i))

/-- Compare the region hom types by projecting the lifted category and
transporting along the context and ordered label comparisons. -/
noncomputable def regionHomEquiv (Γ : VCtx τ) (L : LCtx τ) :
    ((inclusion (Φ := Φ) pe).obj (ctxObj (typeModel pe) Γ) ⟶
      (inclusion (Φ := Φ) pe).obj (labelObj (typeModel pe) L)) ≃
    ((Values.Presented.inclusion P).obj (ctxObj (Values.Presented.typeModel P) Γ) ⟶
      (Values.Presented.inclusion P).obj (labelObj (Values.Presented.typeModel P) L)) :=
  let F := Values.Presented.inclusion P
  let source := F.mapIso (eqToIso (ctxObj_down (Φ := Φ) pe Γ))
  let target := F.mapIso (labelObjIso (Φ := Φ) pe L)
  Iso.homCongr (C := Paper.Extension.Singleton.TypeCategory (Eqv (τ := τ) (Φ := Φ) pe))
    source target

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift
