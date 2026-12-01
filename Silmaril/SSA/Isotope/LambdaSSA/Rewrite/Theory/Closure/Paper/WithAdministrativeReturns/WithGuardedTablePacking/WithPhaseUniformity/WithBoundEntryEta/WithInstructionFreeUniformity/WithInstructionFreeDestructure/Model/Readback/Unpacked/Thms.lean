module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGeneration

/-! # Generated packed arrows of unpacked singleton regions

`unpacked Γ L q` realizes a singleton region at an arbitrary capture `Γ` and
ordered exit list `L`. Its packed arrow is exactly `q`, so every region
equivalent to the unpacking of a generated singleton has a generated packed
arrow, and the readback and validity theorems apply to it.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open Paper.Extension.Singleton (ofRegion)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

section General

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {q r s : Region Φ}

theorem unpacked_valueBranches (hq : ValueBranches [packedInputType Γ] q [packedExitType L]) :
    ValueBranches Γ (unpacked Γ L q) L :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGeneration.unpacked_valueBranches hq

/-- Packing inverts unpacking: the packed arrow of `unpacked Γ L q` is `q`. -/
theorem pack_unpacked (hq : ValueBranches [packedInputType Γ] q [packedExitType L]) :
    pack pe (unpacked_valueBranches hq).hasType = ofRegion (Eqv pe) hq :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGeneration.pack_unpacked pe hq

/-- Generation of packed arrows is invariant under the native relation. -/
theorem generated_pack_of_eqv (hr : HasType Γ r L) (hs : HasType Γ s L) (h : Eqv pe Γ r s L)
    (g : Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe hr)) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe hs) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGeneration.generated_pack_of_eqv pe hr hs h g

/-- A region equivalent to the unpacking of a generated singleton has a
generated packed arrow, at any capture and ordered exit list. -/
theorem generated_pack_of_unpacked (hr : HasType Γ r L)
    (hq : ValueBranches [packedInputType Γ] q [packedExitType L])
    (h : Eqv pe Γ r (unpacked Γ L q) L) (g : Generated (Eqv (τ := τ) (Φ := Φ) pe) (ofRegion (Eqv pe) hq)) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe hr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGeneration.generated_pack_of_unpacked pe hr hq h g

end General

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {q q' r s : Region Ψ}

/-- Completeness for regions equivalent to unpacked generated singletons. -/
theorem eqv_iff_valid_of_unpacked (hr : HasType Γ r L) (hs : HasType Γ s L)
    (hq : ValueBranches [packedInputType Γ] q [packedExitType L])
    (hq' : ValueBranches [packedInputType Γ] q' [packedExitType L])
    (er : Eqv pe Γ r (unpacked Γ L q) L) (es : Eqv pe Γ s (unpacked Γ L q') L)
    (g : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (ofRegion (Eqv pe) hq))
    (g' : Generated (Eqv (τ := Ty κ) (Φ := Ψ) pe) (ofRegion (Eqv pe) hq')) :
    Eqv pe Γ r s L ↔ Valid hr hs :=
  eqv_iff_valid_of_generated pe hr hs (generated_pack_of_unpacked pe hr hq er g)
    (generated_pack_of_unpacked pe hs hq' es g')

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure
