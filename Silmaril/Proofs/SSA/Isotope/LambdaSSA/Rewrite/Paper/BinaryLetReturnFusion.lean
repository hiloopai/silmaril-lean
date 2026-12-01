module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration

/-! # A returned binary let is the binary let of the return -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryLetReturnFusion

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn (presentation Eqv Step)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε)

theorem return_let₂ {Γ : VCtx τ} {A B D : τ} {a b : Tm Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hb : Tm.HasType (B :: A :: Γ) b D) :
    Eqv pe Γ (.br 0 (.let₂ a b)) (.let₂ a (.br 0 b)) [D] := by
  have inner : HasType (B :: A :: Γ) (.let₁ b (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hb (.br rfl (.var (i := 0) rfl))
  refine PackedTermGeneration.returned (presentation pe) (.let₂ ha hb) (.let₂ ha (.br rfl hb)) ?_
  refine PackedLetComposition.toLeast (presentation pe) ((Paper.Extension.Eqv.extra (.let₁ (.let₂ ha hb)
    (.br rfl (.var (i := 0) rfl))) (.let₂ ha inner) (Or.inr (PairTermClosure.of_let₂Return pe (.fuse rfl ha hb)))).trans
    (.let₂ ha (PackedLetComposition.bound (presentation pe) (HasType.br (L := [D]) (ℓ := 0) rfl hb)).symm))

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryLetReturnFusion
