module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructure

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented
open CfgEta.TypeCategory (returnRegion)
open CfgEta.TypeCategory.Retained (distributorRegion)
open Paper.WithCaseReturns (distributorTerm)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

local infixr:70 " ×ₜ " => Silmaril.product
local infixr:65 " ⊕ₜ " => Silmaril.coprod

theorem distributor_return (X A B : τ) :
    Eqv pe [X ×ₜ (A ⊕ₜ B)] (returnRegion (distributorTerm : Tm Φ))
      distributorRegion [(X ×ₜ A) ⊕ₜ (X ×ₜ B)] := by
  let body : Tm Φ :=
    .case (.var 0) (.inl (.pair (.var 2) (.var 0))) (.inr (.pair (.var 2) (.var 0)))
  have ht : Tm.HasType [A ⊕ₜ B, X] body ((X ×ₜ A) ⊕ₜ (X ×ₜ B)) :=
    .case (.var (i := 0) rfl)
      (.inl (.pair (.var (i := 2) rfl) (.var (i := 0) rfl)))
      (.inr (.pair (.var (i := 2) rfl) (.var (i := 0) rfl)))
  let : HasEff Φ Bool := noInstructions
  have pure : Paper.BoundSimulation.InstructionFree body :=
    .case .var (.inl (.pair .var .var)) (.inr (.pair .var .var))
  exact distributorReturn_rewrite_of_unpack (presentation pe)
    (of_destructureReturn pe (.unpack ht pure))

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.InstructionFreeDestructure
