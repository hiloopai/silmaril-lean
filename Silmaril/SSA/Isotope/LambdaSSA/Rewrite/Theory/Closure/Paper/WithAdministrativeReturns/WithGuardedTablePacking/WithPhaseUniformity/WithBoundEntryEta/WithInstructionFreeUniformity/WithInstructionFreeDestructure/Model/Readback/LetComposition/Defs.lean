module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.RetainedLet.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.CfgEta.Category.Tensor.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Values.Discard.Coproducts.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Destructure.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Defs

/-! # Packed returns and retention at an arbitrary capture -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

open Silmaril.DeBruijn (lift)
open CategoryTheory CategoryTheory.Limits

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- The returned term with its argument bound once, on the destructured
record of the capture `Γ`. Its exit is the term's type, untagged. -/
def packedReturn (Γ : VCtx τ) (a : Tm Φ) : Region Φ :=
  (Region.br 0 a).bindBranchArguments.packInputsDestructure Γ

/-- Copy the record of `Γ` and evaluate the term exactly once on the copy:
the result is the record of `A :: Γ`. -/
def retainRegion (Γ : VCtx τ) (a : Tm Φ) : Region Φ :=
  Paper.RetainedLet.diagonal.lsubst (fun _ =>
    (CfgEta.TypeCategory.whiskerLeftRegion (packedReturn Γ a)).renameVars (lift Nat.succ))

variable {ε : Type w} [HasEff Φ ε] {pe : ε}

/-- Strip the tag of a one-exit sum. -/
noncomputable def untag (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe) (A : τ) :
    Paper.Extension.Singleton.ofType p.Eqv (packedExitType [A]) ⟶ Paper.Extension.Singleton.ofType p.Eqv A :=
  Paper.Extension.Singleton.ValueCoproducts.exactCopair p.Eqv (𝟙 _)
    ((Paper.Extension.Singleton.emptyIsInitial p.Eqv).to _)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition
