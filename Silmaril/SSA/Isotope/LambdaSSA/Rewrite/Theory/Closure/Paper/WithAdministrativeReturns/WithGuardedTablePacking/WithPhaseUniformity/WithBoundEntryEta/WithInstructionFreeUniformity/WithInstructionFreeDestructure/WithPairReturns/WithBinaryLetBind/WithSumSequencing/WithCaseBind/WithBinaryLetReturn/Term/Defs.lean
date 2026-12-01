module

public import Silmaril.SSA.Isotope.LambdaSSA.Defs

/-! # Regions without local control-flow graphs

A region is CFG-free when it is built from branches, unary let, binary let
and case only. Its terms are unrestricted.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

universe v
variable {Φ : Type v}

inductive CfgFree : Region Φ → Prop where
  | br (ℓ : Nat) (a : Tm Φ) : CfgFree (.br ℓ a)
  | let₁ (a : Tm Φ) {r : Region Φ} : CfgFree r → CfgFree (.let₁ a r)
  | let₂ (a : Tm Φ) {r : Region Φ} : CfgFree r → CfgFree (.let₂ a r)
  | case (a : Tm Φ) {l r : Region Φ} : CfgFree l → CfgFree r → CfgFree (.case a l r)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn
