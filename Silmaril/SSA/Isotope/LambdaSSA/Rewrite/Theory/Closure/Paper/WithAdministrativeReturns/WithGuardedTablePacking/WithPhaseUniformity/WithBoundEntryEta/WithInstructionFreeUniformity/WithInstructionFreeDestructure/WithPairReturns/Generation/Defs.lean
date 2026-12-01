module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Defs

/-! # Left-to-right pair trees of calls at one capture -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- Terms at one captured variable built from constructor values and
primitive calls on them by possibly effectful pairs, evaluated left to right. -/
inductive PairCallTerm : {X D : τ} → {t : Tm Φ} → Tm.HasType [X] t D → Prop where
  | value {X D : τ} {t : Tm Φ} (ht : Tm.BranchValue [X] t D) : PairCallTerm ht.hasType
  | call {X : τ} {t : Tm Φ} (p : Φ) (ht : Tm.BranchValue [X] t (instrSrc p)) :
      PairCallTerm (.op (f := p) ht.hasType)
  | pair {X A B : τ} {a b : Tm Φ} {ha : Tm.HasType [X] a A} {hb : Tm.HasType [X] b B} :
      PairCallTerm ha → PairCallTerm hb → PairCallTerm (.pair ha hb)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns
