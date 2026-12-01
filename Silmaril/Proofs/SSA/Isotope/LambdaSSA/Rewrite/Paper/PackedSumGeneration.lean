module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Capture.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedPairCallGeneration
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairSumClosure

/-! # Packed generation of sum and empty-elimination trees at arbitrary captures -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing (CaptureSumTerm Step presentation)
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)
open PackedLetComposition PackedSumComposition
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] {pe : ε}
  (p : Presentation (τ := τ) (Φ := Φ) pe)
  (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
  (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Step Δ r s K → p.Eqv Δ r s K)

set_option hygiene false in
local notation "S" => p.Eqv

set_option backward.isDefEq.respectTransparency false in
include includePair in
theorem generated_pack_pair {Γ : VCtx τ} {a b : Tm Φ} {A B : τ} (ta : Tm.HasType Γ a A) (tb : Tm.HasType Γ b B)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl ta)))
    (gb : Generated S (packedBoundArrow S (HasType.br (L := [B]) (ℓ := 0) rfl tb))) :
    Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl (Tm.HasType.pair ta tb))) := by
  have tbw := tb.rename (Ren.wk _ A)
  have inner : HasType (A :: Γ) (.let₁ (b.rename Nat.succ) (.br 0 (.pair (.var 1) (.var 0))) : Region Φ)
      [Silmaril.product A B] :=
    .let₁ tbw (.br rfl (.pair (.var (i := 1) rfl) (.var (i := 0) rfl)))
  have hseq : HasType Γ (.let₁ a (.let₁ (b.rename Nat.succ) (.br 0 (.pair (.var 1) (.var 0)))) : Region Φ)
      [Silmaril.product A B] := .let₁ ta inner
  rw [(pack_eq_iff p _ hseq).2 (toLeast p ((bound p (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl
    (Tm.HasType.pair ta tb))).trans (.extra (Paper.UnaryReturn.returnOnce_valueBranches (.pair ta tb)).hasType hseq
      (Or.inr (includePair (.seq ta tb))))))]
  refine generated_pack_let p ta inner ga ?_
  exact generated_pack_let p tbw (.br rfl (.pair (.var (i := 1) rfl) (.var (i := 0) rfl)))
    (generated_pack_weaken p A _ gb) (PackedPairCallGeneration.generated_newestPair p _ A B)

set_option backward.isDefEq.respectTransparency false in
include includePair includeSum in
/-- Every returned tree of calls, pairs, computed injections and empty
eliminations on captured variables has a generated packed arrow. -/
theorem generated_pack_of {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureSumTerm Γ t A) :
    Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl h.typed)) := by
  induction h with
  | var h => exact PackedPairCallGeneration.generated_var p h
  | call q h => exact (generated_pack_return_iff p (.op (.var h)) _).2 (PackedPairCallGeneration.generated_call p q h)
  | pair ha hb iha ihb => exact generated_pack_pair p includePair ha.typed hb.typed iha ihb
  | inl B ha ih => exact generated_pack_inl p includeSum ha.typed ih
  | inr A hb ih => exact generated_pack_inr p includeSum hb.typed ih
  | abort D ha ih => exact generated_pack_abort p includeSum (L := [D]) rfl ha.typed ih

/-- The specialization to the sum-sequencing presentation. -/
theorem generated_pack (pe : ε) {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureSumTerm Γ t A) :
    Generated (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Eqv (τ := τ) (Φ := Φ) pe)
      (packedBoundArrow (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Eqv (τ := τ) (Φ := Φ) pe)
        (HasType.br (L := [A]) (ℓ := 0) rfl h.typed)) :=
  generated_pack_of (presentation pe) (fun h => PairSumClosure.of_pairReturn pe h) (fun h => PairSumClosure.of_sum pe h) h

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration
