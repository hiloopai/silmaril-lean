module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Complete.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Complete.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Cfg.Example.Thms

/-! # Premise-free completeness at a nested CFG and a two-row CFG

The nested CFG and the two-row fixture of the CFG step are related to any
exactly typed endpoint by the opt-in relation exactly when `Valid` holds. No
generation premise remains.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CompleteExample

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.CfgExample
  (twoRows twoRows_typed)

universe u v w

section Typing

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] (A : τ)

theorem innerRows_typed :
    ∀ i : Fin 2, HasType [A, A, A] (innerRows i : Region Φ) (List.ofFn (fun _ : Fin 2 => A) ++ [A, A]) :=
  Fin.cases (.br rfl (.var (i := 0) rfl)) (fun _ => .br rfl (.var (i := 1) rfl))

theorem inner_typed : HasType [A, A] (inner : Region Φ) [A, A] :=
  .cfg (fun _ : Fin 2 => A) (.br rfl (.var (i := 0) rfl)) (innerRows_typed A)

theorem nested_typed : HasType [A] (nested : Region Φ) [A] :=
  .cfg (fun _ : Fin 1 => A) (.br rfl (.var (i := 0) rfl)) (fun _ => inner_typed A)

end Typing

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε) (A : Ty κ)

/-- The nested CFG against any exactly typed endpoint, with no premise. -/
theorem nested_eqv_iff_valid {s : Region Ψ} (hs : HasType [A] s [A]) :
    Eqv pe [A] nested s [A] ↔ Valid (nested_typed A) hs :=
  eqv_iff_valid pe (nested_typed A) hs

/-- The nested CFG against the direct return of its capture. -/
theorem nested_eqv_return_iff_valid :
    Eqv pe [A] (nested : Region Ψ) (.br 0 (.var 0)) [A] ↔
      Valid (nested_typed A) (.br rfl (.var (i := 0) rfl) : HasType [A] (.br 0 (.var 0) : Region Ψ) [A]) :=
  nested_eqv_iff_valid pe A _

/-- The two-row CFG against any exactly typed endpoint, with no premise. -/
theorem twoRows_eqv_iff_valid {s : Region Ψ} (hs : HasType [A] s [A]) :
    Eqv pe [A] twoRows s [A] ↔ Valid (twoRows_typed A) hs :=
  eqv_iff_valid pe (twoRows_typed A) hs

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.CompleteExample
