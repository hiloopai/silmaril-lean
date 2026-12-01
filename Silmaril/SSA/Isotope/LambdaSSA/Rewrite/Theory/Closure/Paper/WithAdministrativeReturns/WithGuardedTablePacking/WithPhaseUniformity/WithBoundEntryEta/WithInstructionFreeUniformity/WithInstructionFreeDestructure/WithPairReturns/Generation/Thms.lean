module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureGeneration

/-! # Generated returns of left-to-right pair trees

`pack_singleton` holds in every presentation of the least closure: at one
capture and one exit the packed arrow is the record's second projection, the
region, and the tag of the only exit. For `PairCallTerm` the region is
generated, using the pair-return rule for each pair, so readback and the iff
with `Valid` apply to every such returned term.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns

open CategoryTheory
open Paper.Extension.Singleton (ofRegion packedBoundArrow productSnd)
open Paper.Extension.Singleton.Generation (Generated)
open CfgEta.TypeCategory (returnRegion_typed)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

/-- Packing at one capture and one exit, in any presentation of the closure. -/
theorem pack_singleton {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe) {X D : τ} {q : Region Φ}
    (hq : ValueBranches [X] q [D]) :
    packedBoundArrow p.Eqv hq.hasType =
      productSnd p.Eqv (Silmaril.unit : τ) X ≫ ofRegion p.Eqv hq ≫
        ofRegion p.Eqv (.br (ℓ := 0) rfl (.inl (.var (i := 0) rfl)) :
          ValueBranches [D] (.br 0 (.inl (.var 0)) : Region Φ) [packedExitType [D]]) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureGeneration.pack_singleton p hq

variable (pe : ε) {X D : τ} {t : Tm Φ}

theorem generated_return {ht : Tm.HasType [X] t D} (h : PairCallTerm ht) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (ofRegion (Eqv pe) (returnRegion_typed ht)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureGeneration.generated_return pe h

/-- The packed arrow of a returned pair tree of calls is generated. -/
theorem generated_pack {ht : Tm.HasType [X] t D} (h : PairCallTerm ht) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (.br (ℓ := 0) rfl ht : HasType [X] (.br 0 t) [D])) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureGeneration.generated_pack pe h

/-- Completeness for returned left-to-right pair trees of calls. -/
theorem eqv_iff_valid_of_pairCall {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε]
    {X D : Ty κ} {t t' : Tm Ψ} {ht : Tm.HasType [X] t D} {ht' : Tm.HasType [X] t' D}
    (h : PairCallTerm ht) (h' : PairCallTerm ht') :
    Eqv pe [X] (.br 0 t) (.br 0 t') [D] ↔
      Valid (.br (ℓ := 0) rfl ht : HasType [X] (.br 0 t) [D]) (.br (ℓ := 0) rfl ht') :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureGeneration.eqv_iff_valid pe h h'

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns
