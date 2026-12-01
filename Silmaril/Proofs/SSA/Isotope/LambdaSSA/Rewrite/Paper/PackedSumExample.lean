module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration

/-! # Effectful computed injection and empty elimination fixtures -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing (CaptureSumTerm presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Example
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated generated_branchValue)
open PackedLetComposition PackedSumComposition
open CategoryTheory

universe u v w

section Injection

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε) (p q : Φ) (C : τ)

set_option hygiene false in
local notation "S" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Eqv (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe

local notation "Out" => (Silmaril.coprod (Silmaril.product (instrTrg p) (instrTrg q)) C : τ)

theorem pairCalls : CaptureSumTerm [instrSrc q, (instrSrc p : τ)] (.pair (.op p (.var 1)) (.op q (.var 0)) : Tm Φ)
    (Silmaril.product (instrTrg p) (instrTrg q)) :=
  .pair (.call p (i := 1) rfl) (.call q (i := 0) rfl)

theorem injectedPair_typed : HasType [instrSrc q, (instrSrc p : τ)] (injectedPair p q) [Out] :=
  .br rfl (.inl (pairCalls (τ := τ) p q).typed)

theorem boundInjectedPair_typed : HasType [instrSrc q, (instrSrc p : τ)] (boundInjectedPair p q) [Out] :=
  .let₁ (pairCalls (τ := τ) p q).typed (.br rfl (.inl (.var (i := 0) rfl)))

theorem injectedPair_generated : Generated S (packedBoundArrow S (injectedPair_typed (τ := τ) p q C)) :=
  PackedSumGeneration.generated_pack pe (.inl C (pairCalls p q))

/-- Injecting the pair is binding it once and injecting the variable. -/
theorem injectedPair_eqv : S [instrSrc q, instrSrc p] (injectedPair p q) (boundInjectedPair p q) [Out] :=
  toLeast P ((bound P (injectedPair_typed (τ := τ) p q C)).trans
    (.extra (.let₁ (.inl (pairCalls (τ := τ) p q).typed) (.br rfl (.var (i := 0) rfl))) (boundInjectedPair_typed p q C)
      (Or.inr (PairSumClosure.of_sum pe (.inl rfl (pairCalls p q).typed)))))

set_option backward.isDefEq.respectTransparency false in
/-- The pair of calls is retained once, then the left tag of the result is taken. -/
theorem pack_injectedPair :
    packedBoundArrow S (injectedPair_typed (τ := τ) p q C) =
      ofRegion S (retainRegion_typed (pairCalls (τ := τ) p q).typed) ≫
        Paper.Extension.Singleton.productSnd S (packedInputType [instrSrc q, (instrSrc p : τ)])
          (Silmaril.product (instrTrg p) (instrTrg q)) ≫
          ofRegion S (ValueBranches.br (L := [Out]) (ℓ := 0) rfl (.inl (.var (i := 0) rfl))) ≫
            ofRegion S (tag_typed (Φ := Φ) Out) := by
  rw [(pack_eq_iff P _ (boundInjectedPair_typed p q C)).2 (injectedPair_eqv pe p q C)]
  change packedBoundArrow S (HasType.let₁ (pairCalls (τ := τ) p q).typed
    (head_typed (Γ := [instrSrc q, (instrSrc p : τ)]) (ValueBranches.br (L := [Out]) (ℓ := 0) rfl
      (.inl (.var (i := 0) rfl))).hasType)) = _
  rw [pack_let P (pairCalls (τ := τ) p q).typed (head_typed (Γ := [instrSrc q, (instrSrc p : τ)])
      (ValueBranches.br (L := [Out]) (ℓ := 0) rfl (.inl (.var (i := 0) rfl))).hasType),
    pack_head P (ValueBranches.br (L := [Out]) (ℓ := 0) rfl (.inl (.var (i := 0) rfl)))]

set_option backward.isDefEq.respectTransparency false in
theorem boundInjectedPair_generated : Generated S (packedBoundArrow S (boundInjectedPair_typed (τ := τ) p q C)) :=
  generated_pack_let P (pairCalls (τ := τ) p q).typed (.br rfl (.inl (.var (i := 0) rfl)))
    (PackedSumGeneration.generated_pack pe (pairCalls p q))
    (generated_pack_head P (ValueBranches.br (L := [Out]) (ℓ := 0) rfl (.inl (.var (i := 0) rfl)))
      (generated_branchValue _ (.inl (.var (i := 0) rfl))))

end Injection

section Abort

variable {τ : Type u} [TypeFormers τ] (pe : Bool) (Y E D : τ)

set_option hygiene false in
local notation "S" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Eqv (τ := τ) (Φ := Stop) pe
set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Stop) pe

theorem stopCall : CaptureSumTerm [(Silmaril.unit : τ), Y] (.op Stop.stop (.var 0) : Tm Stop) Silmaril.empty :=
  .call Stop.stop (i := 0) rfl

theorem abortCall_typed : HasType [(Silmaril.unit : τ), Y] abortCall [E, D] :=
  .br (rfl : At [E, D] 1 D) (.abort (stopCall Y).typed)

theorem abortTail_typed :
    ValueBranches [(Silmaril.empty : τ)] (.let₁ (.abort (.var 0)) (.br 1 (.var 0)) : Region Stop) [E, D] :=
  .let₁ (.abort (.var (i := 0) rfl)) (.br (rfl : At [E, D] 1 D) (.var (i := 0) rfl))

theorem boundAbort_typed : HasType [(Silmaril.unit : τ), Y] boundAbort [E, D] :=
  .let₁ (stopCall Y).typed (headExits_typed (abortTail_typed E D).hasType)

theorem abortCall_generated : Generated S (packedBoundArrow S (abortCall_typed Y E D)) :=
  generated_pack_abort P (fun h => PairSumClosure.of_sum pe h) (L := [E, D]) rfl (stopCall Y).typed
    (PackedSumGeneration.generated_pack pe (stopCall Y))

/-- Eliminating the empty result is binding the call once and eliminating the variable. -/
theorem abortCall_eqv : S [Silmaril.unit, Y] abortCall boundAbort [E, D] :=
  toLeast P ((bound P (abortCall_typed Y E D)).trans
    (.extra (.let₁ (.abort (stopCall Y).typed) (.br (rfl : At [E, D] 1 D) (.var (i := 0) rfl))) (boundAbort_typed Y E D)
      (Or.inr (PairSumClosure.of_sum pe (.abort (rfl : At [E, D] 1 D) (stopCall Y).typed)))))

set_option backward.isDefEq.respectTransparency false in
/-- The call is retained once, and its empty result leaves through the
second ordered exit by the initial arrow. -/
theorem pack_abortCall :
    packedBoundArrow S (abortCall_typed Y E D) =
      ofRegion S (retainRegion_typed (stopCall Y).typed) ≫
        Paper.Extension.Singleton.productSnd S (packedInputType [(Silmaril.unit : τ), Y]) Silmaril.empty ≫
          ofRegion S (abortTail_typed E D).packExits := by
  rw [(pack_eq_iff P _ (boundAbort_typed Y E D)).2 (abortCall_eqv pe Y E D)]
  change packedBoundArrow S (HasType.let₁ (stopCall Y).typed (headExits_typed (abortTail_typed E D).hasType)) = _
  rw [pack_let P (stopCall Y).typed (headExits_typed (abortTail_typed E D).hasType),
    pack_headExits P (abortTail_typed E D)]

theorem boundAbort_generated : Generated S (packedBoundArrow S (boundAbort_typed Y E D)) :=
  generated_pack_let P (stopCall Y).typed (headExits_typed (abortTail_typed E D).hasType)
    (PackedSumGeneration.generated_pack pe (stopCall Y))
    (generated_pack_headExits P (abortTail_typed E D) (.initial _))

end Abort

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε) (p q : Ψ) (C : Ty κ)

theorem injectedPair_eqv_iff_valid :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Eqv pe [instrSrc q, instrSrc p] (injectedPair p q) (boundInjectedPair p q)
        [(Silmaril.coprod (Silmaril.product (instrTrg p) (instrTrg q)) C : Ty κ)] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid (injectedPair_typed p q C) (boundInjectedPair_typed p q C) :=
  PairSumClosure.eqv_iff_valid_of_generated pe _ _ (injectedPair_generated pe p q C) (boundInjectedPair_generated pe p q C)

theorem abortCall_eqv_iff_valid {κ : Type 1} (pe : Bool) (Y E D : Ty κ) :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Eqv pe [Silmaril.unit, Y] abortCall boundAbort [E, D] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid (abortCall_typed Y E D) (boundAbort_typed Y E D) :=
  PairSumClosure.eqv_iff_valid_of_generated pe _ _ (abortCall_generated pe Y E D) (boundAbort_generated pe Y E D)

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample
