module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Capture.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Sum.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample

/-! # Computed injection and empty elimination on captured calls

The pair of calls on two captures is evaluated once and receives the left
tag. The empty-typed call is evaluated once and leaves through the second
ordered exit. Each region is derived equal to its bound form, both forms are
generated, and over free codes the extension agrees with `Valid` on them.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Example

open CategoryTheory
open Paper.Extension.Singleton (ofRegion packedBoundArrow productSnd)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

section Injection

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε) (p q : Φ) (C : τ)

local notation "Out" => (Silmaril.coprod (Silmaril.product (instrTrg p) (instrTrg q)) C : τ)

theorem pairCalls : CaptureSumTerm [instrSrc q, (instrSrc p : τ)] (.pair (.op p (.var 1)) (.op q (.var 0)) : Tm Φ)
    (Silmaril.product (instrTrg p) (instrTrg q)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.pairCalls p q

theorem injectedPair_typed : HasType [instrSrc q, (instrSrc p : τ)] (injectedPair p q) [Out] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.injectedPair_typed p q C

theorem boundInjectedPair_typed : HasType [instrSrc q, (instrSrc p : τ)] (boundInjectedPair p q) [Out] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.boundInjectedPair_typed p q C

theorem injectedPair_eqv : Eqv pe [instrSrc q, instrSrc p] (injectedPair p q) (boundInjectedPair p q) [Out] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.injectedPair_eqv pe p q C

theorem injectedPair_generated : Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (injectedPair_typed (τ := τ) p q C)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.injectedPair_generated pe p q C

theorem boundInjectedPair_generated :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (boundInjectedPair_typed (τ := τ) p q C)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.boundInjectedPair_generated pe p q C

/-- The pair of calls is retained once, then the left tag of the result is taken. -/
theorem pack_injectedPair :
    pack pe (injectedPair_typed (τ := τ) p q C) =
      ofRegion (Eqv pe) (LetComposition.retainRegion_typed (pairCalls (τ := τ) p q).typed) ≫
        productSnd (Eqv pe) (packedInputType [instrSrc q, (instrSrc p : τ)]) (Silmaril.product (instrTrg p) (instrTrg q)) ≫
          ofRegion (Eqv pe) (ValueBranches.br (L := [Out]) (ℓ := 0) rfl (.inl (.var (i := 0) rfl))) ≫
            ofRegion (Eqv pe) (LetComposition.tag_typed (Φ := Φ) Out) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.pack_injectedPair pe p q C

end Injection

section Abort

variable {τ : Type u} [TypeFormers τ] (pe : Bool) (Y E D : τ)

theorem stopCall : CaptureSumTerm [(Silmaril.unit : τ), Y] (.op Stop.stop (.var 0) : Tm Stop) Silmaril.empty :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.stopCall Y

theorem abortTail_typed :
    ValueBranches [(Silmaril.empty : τ)] (.let₁ (.abort (.var 0)) (.br 1 (.var 0)) : Region Stop) [E, D] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.abortTail_typed E D

theorem abortCall_typed : HasType [(Silmaril.unit : τ), Y] abortCall [E, D] := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.abortCall_typed Y E D
theorem boundAbort_typed : HasType [(Silmaril.unit : τ), Y] boundAbort [E, D] := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.boundAbort_typed Y E D

theorem abortCall_eqv : Eqv pe [Silmaril.unit, Y] abortCall boundAbort [E, D] := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.abortCall_eqv pe Y E D

theorem abortCall_generated : Generated (Eqv (τ := τ) (Φ := Stop) pe) (pack pe (abortCall_typed Y E D)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.abortCall_generated pe Y E D

theorem boundAbort_generated : Generated (Eqv (τ := τ) (Φ := Stop) pe) (pack pe (boundAbort_typed Y E D)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.boundAbort_generated pe Y E D

/-- The call is retained once and its empty result leaves through the second
ordered exit by the initial arrow. -/
theorem pack_abortCall :
    pack pe (abortCall_typed Y E D) =
      ofRegion (Eqv pe) (LetComposition.retainRegion_typed (stopCall Y).typed) ≫
        productSnd (Eqv pe) (packedInputType [(Silmaril.unit : τ), Y]) Silmaril.empty ≫
          ofRegion (Eqv pe) (abortTail_typed E D).packExits :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.pack_abortCall pe Y E D

end Abort

theorem injectedPair_eqv_iff_valid {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε]
    (pe : ε) (p q : Ψ) (C : Ty κ) :
    Eqv pe [instrSrc q, instrSrc p] (injectedPair p q) (boundInjectedPair p q)
        [(Silmaril.coprod (Silmaril.product (instrTrg p) (instrTrg q)) C : Ty κ)] ↔
      Valid (injectedPair_typed p q C) (boundInjectedPair_typed p q C) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.injectedPair_eqv_iff_valid pe p q C

theorem abortCall_eqv_iff_valid {κ : Type 1} (pe : Bool) (Y E D : Ty κ) :
    Eqv pe [Silmaril.unit, Y] abortCall boundAbort [E, D] ↔
      Valid (abortCall_typed Y E D) (boundAbort_typed Y E D) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumExample.abortCall_eqv_iff_valid pe Y E D

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Example
