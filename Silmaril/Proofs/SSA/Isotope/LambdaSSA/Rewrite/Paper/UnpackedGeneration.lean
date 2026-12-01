module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Family.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.CfgEta.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Destructure.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.JoinedInputPacking
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds

/-! # Packed arrows of unpacked singleton regions -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGeneration

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure
  (presentation unpacked of_instructionFreeUniformity)
open Paper.Extension.Singleton (ofRegion ofRegion_eq_iff)
open Paper.Extension.Singleton.Generation (Generated)
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "S" => WithInstructionFreeDestructure.Eqv (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "J" => Paper.Extension.Eqv (fun Γ r s L => (P).seed Γ r s L ∨ S Γ r s L)

variable {Γ : VCtx τ} {L : LCtx τ} {q : Region Φ}

theorem unpacked_valueBranches
    (hq : ValueBranches [packedInputType Γ] q [packedExitType L]) :
    ValueBranches Γ (unpacked Γ L q) L :=
  JoinedInputPacking.unpack_valueBranches (hq.lsubst (unpackExits_valueFamily [packedInputType Γ] L))

set_option backward.isDefEq.respectTransparency false in
/-- The packed arrow of an unpacked singleton region is that singleton region. -/
theorem pack_unpacked (hq : ValueBranches [packedInputType Γ] q [packedExitType L]) :
    WithInstructionFreeDestructure.pack pe (unpacked_valueBranches hq).hasType = ofRegion S hq := by
  have hR := unpacked_valueBranches hq
  have hU : ValueBranches [packedInputType Γ] (q.lsubst (fun _ => unpackExits L)) L :=
    hq.lsubst (unpackExits_valueFamily [packedInputType Γ] L)
  have hX := hR.hasType.bindBranchArguments.packInputsDestructure
  have bound : J Γ (unpacked Γ L q) (unpacked Γ L q).bindBranchArguments L :=
    (Paper.WithBoundEntryEta.bindBranchArguments_eqv hR.hasType).mapSeed
      (fun h => Or.inl ((P).includesJoined (Or.inr h)))
  have packed : J [packedInputType Γ]
      ((unpacked Γ L q).bindBranchArguments.packInputsDestructure Γ)
      ((unpacked Γ L q).packInputsDestructure Γ) L :=
    JoinedInputPacking.pack_congr bound.symm
  have repacked : J [packedInputType Γ] ((unpacked Γ L q).packInputsDestructure Γ)
      (q.lsubst (fun _ => unpackExits L)) L :=
    (JoinedInputPacking.repack_unpack hU.hasType).mapSeed
      (fun h => Or.inr (h.elim (ChosenInstructionFreeSeeds.includeProjection (P)) (P).includesUnitEta))
  have exits := Paper.Extension.Eqv.lsubstPost (packed.trans repacked) hX hU
    (fun _ _ hi => (packExits_valueFamily [packedInputType Γ] L hi).hasType)
  have decoded : J [packedInputType Γ] (q.lsubst (fun _ => unpackExits L)).packExits q [packedExitType L] :=
    .paper (.cfgEta (.native hq.pack_unpackExits))
  have least : S [packedInputType Γ]
      ((unpacked Γ L q).bindBranchArguments.packInputsDestructure Γ).packExits q [packedExitType L] :=
    Paper.Extension.Singleton.Uniformity.closed.contextual (exits.trans decoded)
  exact (ofRegion_eq_iff S hX.packExits hq).2 (.extra hX.packExits.hasType hq.hasType least)

/-- Generation is invariant under the native relation at the original interface. -/
theorem generated_pack_of_eqv {r s : Region Φ} (hr : HasType Γ r L) (hs : HasType Γ s L)
    (h : S Γ r s L) (g : Generated S (WithInstructionFreeDestructure.pack pe hr)) :
    Generated S (WithInstructionFreeDestructure.pack pe hs) :=
  (WithInstructionFreeDestructure.pack_eq_iff pe hr hs).2 h ▸ g

/-- A region equivalent to an unpacked generated singleton has a generated packed arrow. -/
theorem generated_pack_of_unpacked {r : Region Φ} (hr : HasType Γ r L)
    (hq : ValueBranches [packedInputType Γ] q [packedExitType L])
    (h : S Γ r (unpacked Γ L q) L) (g : Generated S (ofRegion S hq)) :
    Generated S (WithInstructionFreeDestructure.pack pe hr) :=
  ((WithInstructionFreeDestructure.pack_eq_iff pe hr (unpacked_valueBranches hq).hasType).2 h).symm ▸
    (pack_unpacked pe hq).symm ▸ g

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGeneration
