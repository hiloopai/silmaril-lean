module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.ObjectLift.Defs

/-! # Object lift of the small chosen syntax model

The syntax and quotient remain at their original universes. Only the objects
of the chosen value and computation categories are lifted to `Type 1`. This is
the instance of the presentation-generic `Values.Presented.ObjectLift` at the
destructure presentation.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift

open CategoryTheory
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
abbrev Values₁ : Type 1 := Values.Presented.ObjectLift.Values₁ P

/-- The computation quotient with `Type 1` objects and the original homs. -/
abbrev Computations₁ : Type 1 := Values.Presented.ObjectLift.Computations₁ P

/-- The original inclusion acting on the lifted objects and on the same arrows. -/
abbrev inclusion : Values₁ (τ := τ) (Φ := Φ) pe ⥤ Computations₁ (τ := τ) (Φ := Φ) pe :=
  Values.Presented.ObjectLift.inclusion P

/-- Interpret the original small syntax types in the lifted value category. -/
noncomputable abbrev typeModel : TypeModel τ (Values₁ (τ := τ) (Φ := Φ) pe) :=
  Values.Presented.ObjectLift.typeModel P

/-- Opcode denotations are the same projected primitive returns. -/
abbrev instructions : InstructionModel (inclusion (τ := τ) (Φ := Φ) pe) (typeModel pe) Φ :=
  Values.Presented.ObjectLift.instructions P

/-- The Cartesian context keeps its original object under projection. -/
theorem ctxObj_down (Γ : VCtx τ) :
    (ctxObj (typeModel (Φ := Φ) pe) Γ).down = ctxObj (Values.Presented.typeModel P) Γ :=
  Values.Presented.ObjectLift.ctxObj_down P Γ

/-- The finite label coproduct is compared using the original ordered family of injections. -/
noncomputable abbrev labelObjIso (L : LCtx τ) :
    (labelObj (typeModel (Φ := Φ) pe) L).down ≅ labelObj (Values.Presented.typeModel P) L :=
  Values.Presented.ObjectLift.labelObjIso P L

/-- Compare the region hom types by projecting the lifted category and
transporting along the context and ordered label comparisons. -/
noncomputable abbrev regionHomEquiv (Γ : VCtx τ) (L : LCtx τ) :
    ((inclusion (Φ := Φ) pe).obj (ctxObj (typeModel pe) Γ) ⟶
      (inclusion (Φ := Φ) pe).obj (labelObj (typeModel pe) L)) ≃
    ((Values.Presented.inclusion P).obj (ctxObj (Values.Presented.typeModel P) Γ) ⟶
      (Values.Presented.inclusion P).obj (labelObj (Values.Presented.typeModel P) L)) :=
  Values.Presented.ObjectLift.regionHomEquiv P Γ L

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.ObjectLift
