module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryLetReturnFusion

/-! # A returned binary let is the binary let of the return

In the binary-let-return closure, returning `let₂ a b` through exit `0` is
the binary let of `a` around the return of `b`, at any capture and any
product decomposition of the scrutinee. It combines once-bound η, the
`fuse` seed and congruence under binary let.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε)

theorem return_let₂ {Γ : VCtx τ} {A B D : τ} {a b : Tm Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hb : Tm.HasType (B :: A :: Γ) b D) :
    Eqv pe Γ (.br 0 (.let₂ a b)) (.let₂ a (.br 0 b)) [D] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryLetReturnFusion.return_let₂ pe ha hb

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn
