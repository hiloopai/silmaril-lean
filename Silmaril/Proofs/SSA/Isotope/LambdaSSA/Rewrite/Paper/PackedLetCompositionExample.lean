module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Thms
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.UnaryReturn.Defs

/-! # Two-capture effect order through packed let composition -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure (presentation pack)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition (retainRegion)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.Example
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated generated_branchValue generated_primitive_branchValue)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε)

set_option hygiene false in
local notation "S" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Eqv (τ := τ) (Φ := Φ) pe
set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Φ) pe

variable (p q : Φ)

theorem firstThenSecond_typed :
    HasType [instrSrc q, instrSrc p] (firstThenSecond p q) [(instrTrg q : τ)] :=
  .let₁ (.op (.var (i := 1) rfl)) (.let₁ (.op (.var (i := 1) rfl)) (.br rfl (.var (i := 0) rfl)))

theorem secondThenFirst_typed :
    HasType [instrSrc q, instrSrc p] (secondThenFirst p q) [(instrTrg q : τ)] :=
  .let₁ (.op (.var (i := 0) rfl)) (.let₁ (.op (.var (i := 2) rfl)) (.br rfl (.var (i := 1) rfl)))

set_option backward.isDefEq.respectTransparency false in
/-- A call on the newest capture, returned once, is generated at any capture. -/
theorem call_head (r : Φ) (Δ : VCtx τ) :
    Generated S (packedBoundArrow S (head_typed (Γ := Δ)
      (Paper.UnaryReturn.returnOnce_valueBranches (.op (f := r) (.var (i := 0) (rfl : At [(instrSrc r : τ)] 0 _)))).hasType)) :=
  generated_pack_head P _ (generated_primitive_branchValue S r (.var (i := 0) rfl))

set_option backward.isDefEq.respectTransparency false in
theorem var_head (D : τ) (Δ : VCtx τ) :
    Generated S (packedBoundArrow S (head_typed (Γ := Δ)
      (ValueBranches.br (ℓ := 0) (L := [D]) rfl (.var (i := 0) (rfl : At [D] 0 D)) : ValueBranches [D] (.br 0 (.var 0) : Region Φ) [D]).hasType)) :=
  generated_pack_head P _ (generated_branchValue S (.var (i := 0) rfl))

set_option backward.isDefEq.respectTransparency false in
/-- `p` on `X` then `q` on `Y` is generated. -/
theorem firstThenSecond_generated : Generated S (pack pe (firstThenSecond_typed (τ := τ) p q)) := by
  refine generated_pack_let P (.op (.var (i := 1) rfl)) (.let₁ (.op (.var (i := 1) rfl)) (.br rfl (.var (i := 0) rfl))) ?_ ?_
  · refine (generated_pack_return_iff P (.op (f := p) (.var (i := 1) (rfl : At [instrSrc q, (instrSrc p : τ)] 1 _))) ?_).2 ?_
    · exact (head_typed (Γ := []) (Paper.UnaryReturn.returnOnce_valueBranches (.op (f := p) (.var (i := 0) rfl))).hasType).renameVars
        (Ren.wk [instrSrc p] (instrSrc q))
    · exact generated_pack_weaken P (instrSrc q) _ (call_head pe p [])
  · refine generated_pack_let P (.op (.var (i := 1) rfl)) (.br rfl (.var (i := 0) rfl)) ?_
      (var_head pe (instrTrg q) [instrTrg p, instrSrc q, instrSrc p])
    refine (generated_pack_return_iff P (.op (f := q) (.var (i := 1) (rfl : At [instrTrg p, instrSrc q, (instrSrc p : τ)] 1 _))) ?_).2 ?_
    · exact (head_typed (Γ := [instrSrc p]) (Paper.UnaryReturn.returnOnce_valueBranches (.op (f := q) (.var (i := 0) rfl))).hasType).renameVars
        (Ren.wk [instrSrc q, instrSrc p] (instrTrg p))
    · exact generated_pack_weaken P (instrTrg p) _ (call_head pe q [instrSrc p])

set_option backward.isDefEq.respectTransparency false in
/-- `q` on `Y` then `p` on `X` is generated. -/
theorem secondThenFirst_generated : Generated S (pack pe (secondThenFirst_typed (τ := τ) p q)) := by
  refine generated_pack_let P (.op (.var (i := 0) rfl)) (.let₁ (.op (.var (i := 2) rfl)) (.br rfl (.var (i := 1) rfl))) ?_ ?_
  · refine (generated_pack_return_iff P (.op (f := q) (.var (i := 0) (rfl : At [instrSrc q, (instrSrc p : τ)] 0 _))) ?_).2 ?_
    · exact head_typed (Γ := [instrSrc p]) (Paper.UnaryReturn.returnOnce_valueBranches (.op (f := q) (.var (i := 0) rfl))).hasType
    · exact call_head pe q [instrSrc p]
  · refine generated_pack_let P (.op (.var (i := 2) rfl)) (.br rfl (.var (i := 1) rfl)) ?_ ?_
    · refine (generated_pack_return_iff P (.op (f := p) (.var (i := 2) (rfl : At [instrTrg q, instrSrc q, (instrSrc p : τ)] 2 _))) ?_).2 ?_
      · exact ((head_typed (Γ := []) (Paper.UnaryReturn.returnOnce_valueBranches (.op (f := p) (.var (i := 0) rfl))).hasType).renameVars
          (Ren.wk [instrSrc p] (instrSrc q))).renameVars (Ren.wk [instrSrc q, instrSrc p] (instrTrg q))
      · exact generated_pack_weaken P (instrTrg q) _ (generated_pack_weaken P (instrSrc q) _ (call_head pe p []))
    · exact generated_pack_weaken P (instrTrg p) _ (var_head pe (instrTrg q) [instrSrc q, instrSrc p])

set_option backward.isDefEq.respectTransparency false in
/-- The packed arrow retains the record and runs `p` on `X` before `q` on `Y`. -/
theorem pack_firstThenSecond :
    pack pe (firstThenSecond_typed (τ := τ) p q) =
      ofRegion S (retainRegion_typed (Γ := [instrSrc q, instrSrc p]) (.op (f := p) (.var (i := 1) rfl))) ≫
        ofRegion S (retainRegion_typed (Γ := [instrTrg p, instrSrc q, instrSrc p]) (.op (f := q) (.var (i := 1) rfl))) ≫
          packedBoundArrow S (HasType.br (L := [(instrTrg q : τ)]) (ℓ := 0) rfl
            (.var (Γ := [instrTrg q, instrTrg p, instrSrc q, instrSrc p]) (i := 0) rfl)) := by
  change packedBoundArrow S (HasType.let₁ (A := instrTrg p) (.op (.var (i := 1) rfl))
    (.let₁ (A := instrTrg q) (.op (.var (i := 1) rfl)) (.br rfl (.var (i := 0) rfl)))) = _
  rw [pack_let P (.op (.var (i := 1) rfl)) (.let₁ (A := instrTrg q) (.op (.var (i := 1) rfl)) (.br rfl (.var (i := 0) rfl))),
    pack_let P (.op (.var (i := 1) rfl)) (.br rfl (.var (i := 0) rfl))]

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε) (p q : Ψ)

/-- Completeness holds for the two effect orders on distinct captures. -/
theorem eqv_iff_valid :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Eqv pe [instrSrc q, instrSrc p] (firstThenSecond p q) (secondThenFirst p q) [(instrTrg q : Ty κ)] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid
        (firstThenSecond_typed (τ := Ty κ) p q) (secondThenFirst_typed p q) :=
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.eqv_iff_valid_of_generated pe _ _ (firstThenSecond_generated pe p q) (secondThenFirst_generated pe p q)

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample
