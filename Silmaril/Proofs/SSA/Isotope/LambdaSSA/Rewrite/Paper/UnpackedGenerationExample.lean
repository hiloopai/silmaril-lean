module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Unpacked.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Unpacked.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Category.Syntax.Iteration.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Iteration.Thms

/-! # Generation of the sum-dispatch fixture -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGenerationExample

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure (presentation unpacked)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Example
open Paper.Extension.Singleton (ofRegion)
open Paper.Extension.Singleton.Generation (Generated generated_branchValue exactCopair_ofRegion)
open CfgEta.TypeCategory (seqValueBranches caseValueBranches productSndBranches)
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε) (A B : τ)

set_option hygiene false in
local notation "S" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Eqv (τ := τ) (Φ := Φ) pe
local notation "Sum" => Silmaril.coprod A B
local notation "In" => packedInputType [Silmaril.coprod A B]
local notation "Out" => packedExitType [A, B]

theorem route_typed {D : τ} {a b : Tm Φ} (ha : Tm.BranchValue [A] a D) (hb : Tm.BranchValue [B] b D) :
    ValueBranches [In] (route a b) [D] :=
  seqValueBranches (productSndBranches (Silmaril.unit : τ) Sum) (caseValueBranches (.br rfl ha) (.br rfl hb))

set_option backward.isDefEq.respectTransparency false in
theorem route_generated {D : τ} {a b : Tm Φ} (ha : Tm.BranchValue [A] a D) (hb : Tm.BranchValue [B] b D) :
    Generated S (ofRegion S (route_typed A B ha hb)) := by
  have eq : ofRegion S (productSndBranches (Silmaril.unit : τ) Sum) ≫
        ofRegion S (caseValueBranches (.br rfl ha) (.br rfl hb)) = ofRegion S (route_typed A B ha hb) :=
    ((Paper.Extension.Singleton.projection S).map_comp _ _).symm.trans
      (congrArg (Paper.Extension.Singleton.projection S).map
        (Paper.TypeCategory.ofRegion_comp _ _ (route_typed A B ha hb)))
  rw [← eq, ← exactCopair_ofRegion S (.br rfl ha) (.br rfl hb)]
  exact .comp (.snd _ _) (.copair (generated_branchValue S ha) (generated_branchValue S hb))

theorem direct_typed : ValueBranches [In] (direct : Region Φ) [Out] :=
  route_typed A B (.inl (.var (i := 0) rfl)) (.inr (.inl (.var (i := 0) rfl)))

theorem direct_generated : Generated S (ofRegion S (direct_typed (Φ := Φ) A B)) :=
  route_generated pe A B (.inl (.var (i := 0) rfl)) (.inr (.inl (.var (i := 0) rfl)))

theorem loop_typed : ValueBranches [In] (loop A B : Region Φ) [Out] :=
  SyntacticCategory.iterateRegion_valueBranches
    (route_typed A B (.inl (.inl (.var (i := 0) rfl))) (.inl (.inr (.inl (.var (i := 0) rfl)))))

set_option backward.isDefEq.respectTransparency false in
theorem loop_generated : Generated S (ofRegion S (loop_typed (Φ := Φ) A B)) := by
  let body := route_typed (Φ := Φ) A B (D := Silmaril.coprod Out In)
    (.inl (.inl (.var (i := 0) rfl))) (.inl (.inr (.inl (.var (i := 0) rfl))))
  have eq : Paper.Extension.Singleton.iterateSum S (ofRegion S body) = ofRegion S (loop_typed (Φ := Φ) A B) :=
    (Paper.Extension.Singleton.iterateSum_map S (Paper.TypeCategory.ofRegion body)).trans
      (congrArg (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.iterateSum_ofRegion body))
  exact eq ▸ .iterate (route_generated pe A B (.inl (.inl (.var (i := 0) rfl))) (.inl (.inr (.inl (.var (i := 0) rfl)))))

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε) (A B : Ty κ)

theorem loopRegion_eqv_iff_valid :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Eqv pe [Silmaril.coprod A B] (loopRegion A B : Region Ψ) (directRegion A B) [A, B] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid
        (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.unpacked_valueBranches (loop_typed (Φ := Ψ) A B)).hasType
        (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.unpacked_valueBranches (direct_typed (Φ := Ψ) A B)).hasType :=
  let hr := (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.unpacked_valueBranches (loop_typed (Φ := Ψ) A B)).hasType
  let hs := (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.unpacked_valueBranches (direct_typed (Φ := Ψ) A B)).hasType
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.eqv_iff_valid_of_unpacked pe hr hs (loop_typed A B) (direct_typed A B)
    ((Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.pack_eq_iff pe hr hr).1 rfl) ((Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.pack_eq_iff pe hs hs).1 rfl)
    (loop_generated pe A B) (direct_generated pe A B)

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.UnpackedGenerationExample
