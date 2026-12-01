module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureClosure
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.CfgEta.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Destructure.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.JoinedInputPacking
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds

/-! # Packed generation of left-to-right pair trees at one capture -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureGeneration

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Paper.Extension.Singleton (ofRegion ofRegion_eq_iff packedBoundArrow productSnd)
open Paper.Extension.Singleton.Generation (Generated generated_branchValue generated_primitive_branchValue)
open CfgEta.TypeCategory (returnRegion returnRegion_typed seqValueBranches productSndBranches)
open Silmaril.DeBruijn (lift)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε}

section Singleton

variable {X D : τ} {q : Region Φ}

theorem singleton_substVars (hq : HasType [X] q [D]) (θ : Nat → Tm Φ) :
    q.substVars θ = q.substVars (fun _ => θ 0) := by
  conv_lhs => rw [← hq.substVars_singleton_fixed (θ := fun _ => .var 0) rfl]
  rw [Region.substVars_comp]
  rfl

/-- Destructuring a one-field record is the second projection followed by the region. -/
theorem packInputsDestructure_singleton (hq : HasType [X] q [D]) :
    q.packInputsDestructure [X] =
      (Region.let₂ (.var 0) (.br 0 (.var 0))).lsubst (fun _ => q.renameVars (lift Nat.succ)) := by
  simp only [packInputsDestructure, InputDestructure.split, Region.lsubst, Region.liftLSubstVars]
  congr 1
  simp only [Region.renameVars_eq_substVars, Region.substVars_comp]
  refine (singleton_substVars hq _).trans (Eq.symm ((singleton_substVars hq _).trans ?_))
  rfl

variable (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "J" => Paper.Extension.Eqv (fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L)

theorem tag_typed (D : τ) :
    ValueBranches [D] (.br 0 (.inl (.var 0)) : Region Φ) [packedExitType [D]] :=
  .br (ℓ := 0) rfl (.inl (.var (i := 0) rfl))

set_option backward.isDefEq.respectTransparency false in
/-- At one capture and one exit, the packed arrow is the region between the
record's second projection and the tag of the only exit. -/
theorem pack_singleton (hq : ValueBranches [X] q [D]) :
    packedBoundArrow S hq.hasType =
      productSnd S (Silmaril.unit : τ) X ≫ ofRegion S hq ≫ ofRegion S (tag_typed (Φ := Φ) D) := by
  have hs := seqValueBranches (productSndBranches (Silmaril.unit : τ) X) hq
  have hst := seqValueBranches hs (tag_typed (Φ := Φ) D)
  have comp : productSnd S (Silmaril.unit : τ) X ≫ ofRegion S hq ≫ ofRegion S (tag_typed (Φ := Φ) D) =
      ofRegion S hst := by
    rw [← Category.assoc]
    have e1 : productSnd S (Silmaril.unit : τ) X ≫ ofRegion S hq = ofRegion S hs :=
      ((Paper.Extension.Singleton.projection S).map_comp _ _).symm.trans
        (congrArg (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.ofRegion_comp _ _ hs))
    rw [e1]
    exact ((Paper.Extension.Singleton.projection S).map_comp _ _).symm.trans
      (congrArg (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.ofRegion_comp _ _ hst))
  rw [comp]
  have hX := hq.hasType.bindBranchArguments.packInputsDestructure
  have bound : J [X] q q.bindBranchArguments [D] :=
    (Paper.WithBoundEntryEta.bindBranchArguments_eqv hq.hasType).mapSeed
      (fun h => Or.inl (p.includesJoined (Or.inr h)))
  have packed : J [packedInputType [X]] (q.bindBranchArguments.packInputsDestructure [X])
      (q.packInputsDestructure [X]) [D] :=
    JoinedInputPacking.pack_congr bound.symm
  rw [packInputsDestructure_singleton hq.hasType] at packed
  have exits := Paper.Extension.Eqv.lsubstPost packed hX hs
    (fun _ _ hi => (packExits_valueFamily [packedInputType [X]] [D] hi).hasType)
  have tagged : J [packedInputType [X]]
      ((Region.let₂ (.var 0) (.br 0 (.var 0))).lsubst (fun _ => q.renameVars (lift Nat.succ))).packExits
      (((Region.let₂ (.var 0) (.br 0 (.var 0))).lsubst (fun _ => q.renameVars (lift Nat.succ))).lsubst
        (fun _ => (Region.br 0 (.inl (.var 0)) : Region Φ).renameVars (lift Nat.succ))) [packedExitType [D]] := by
    refine .paper (.lsubstCongr hs ?_)
    intro i A hi
    cases i with
    | zero =>
      cases Option.some.inj hi
      exact Paper.Eqv.refl (.br (ℓ := 0) rfl (.inl (.var (i := 0) rfl)))
    | succ i => simp [At] at hi
  have least : S [packedInputType [X]] ((q.bindBranchArguments.packInputsDestructure [X]).packExits) _
      [packedExitType [D]] :=
    Paper.Extension.Singleton.Uniformity.closed.contextual (exits.trans tagged)
  exact (ofRegion_eq_iff S hX.packExits hst).2 (.extra hX.packExits.hasType hst.hasType least)

end Singleton

section Terms

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns (presentation PairCallTerm)
open CfgEta.TypeCategory (returnRegion_branchValue)

variable (pe : ε)

set_option hygiene false in
local notation "E" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Eqv (τ := τ) (Φ := Φ) pe

theorem returnRegion_eq_bound {X D : τ} {t : Tm Φ} {ht : Tm.HasType [X] t D} (h : PairCallTerm ht) :
    returnRegion t = (Region.br 0 t).bindBranchArguments := by
  cases h with
  | value ht => cases ht <;> rfl
  | call p ht => rfl
  | pair ha hb => rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every left-to-right pair tree of calls returns a generated arrow. -/
theorem generated_return {X D : τ} {t : Tm Φ} {ht : Tm.HasType [X] t D} (h : PairCallTerm ht) :
    Generated E (ofRegion E (returnRegion_typed ht)) := by
  induction h with
  | value ht =>
    have eq : ofRegion E (returnRegion_typed ht.hasType) = ofRegion E (.br (ℓ := 0) rfl ht) :=
      (ofRegion_eq_iff _ _ _).2 (.paper (.cfgEta (.native (.base (returnRegion_branchValue ht)))))
    exact eq ▸ generated_branchValue _ ht
  | call p ht => exact generated_primitive_branchValue _ p ht
  | @pair A B a b ha hb _ _ ga gb =>
    exact PairReturnGeneration.generated_returnPair _
      (fun h => PairDestructureClosure.of_pairReturn pe h)
      (fun h => ChosenInstructionFreeSeeds.includeUnary (presentation pe) h) ha hb ga gb

set_option backward.isDefEq.respectTransparency false in
/-- The packed arrow of the returned term, at the record of its capture and
the tagged sum of its only exit, is generated. -/
theorem generated_pack {X D : τ} {t : Tm Φ} {ht : Tm.HasType [X] t D} (h : PairCallTerm ht) :
    Generated E (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.pack pe (.br (ℓ := 0) rfl ht : HasType [X] (.br 0 t) [D])) := by
  have hR := returnRegion_typed ht
  have eq : Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.pack pe (.br (ℓ := 0) rfl ht : HasType [X] (.br 0 t) [D]) =
      Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.pack pe hR.hasType := by
    apply (PairDestructureClosure.pack_eq_iff pe _ _).2
    rw [returnRegion_eq_bound h]
    exact Paper.Extension.Singleton.Uniformity.closed.contextual
      ((Paper.WithBoundEntryEta.bindBranchArguments_eqv (.br (ℓ := 0) rfl ht)).mapSeed
        (fun h => Or.inl ((presentation pe).includesJoined (Or.inr h))))
  have bridge := pack_singleton (presentation pe) hR
  rw [eq]
  change Generated _ (packedBoundArrow _ _)
  rw [bridge]
  exact .comp (.snd _ _) (.comp (generated_return pe h) (generated_branchValue _ (.inl (.var (i := 0) rfl))))

end Terms

section ExactValidity

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns (PairCallTerm)

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {X D : Ty κ} {t t' : Tm Ψ}

/-- Completeness for returned left-to-right pair trees of calls at one capture. -/
theorem eqv_iff_valid {ht : Tm.HasType [X] t D} {ht' : Tm.HasType [X] t' D}
    (h : PairCallTerm ht) (h' : PairCallTerm ht') :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Eqv pe [X] (.br 0 t) (.br 0 t') [D] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid
        (.br (ℓ := 0) rfl ht : HasType [X] (.br 0 t) [D]) (.br (ℓ := 0) rfl ht') :=
  PairDestructureClosure.eqv_iff_valid_of_generated pe _ _ (generated_pack pe h) (generated_pack pe h')

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureGeneration
