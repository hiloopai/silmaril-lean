module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.Capture.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairDestructureClosure
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.UnaryReturn.Defs

/-! # Packed generation of pair trees of calls at arbitrary captures -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedPairCallGeneration

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns (presentation CaptureCallTerm)
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated generated_branchValue generated_primitive_branchValue)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] {pe : ε}
  (p : Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "P" => p

set_option backward.isDefEq.respectTransparency false in
theorem generated_var : ∀ {Γ : VCtx τ} {i : Nat} {A : τ} (h : At Γ i A),
    Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl (.var h : Tm.HasType Γ (.var i : Tm Φ) A)))
  | [], _, _, h => by simp [At] at h
  | Y :: Γ, 0, A, h => by
    cases Option.some.inj h
    exact generated_pack_head P (ValueBranches.br (ℓ := 0) (L := [Y]) rfl (.var (i := 0) rfl))
      (generated_branchValue S (.var (i := 0) rfl))
  | Y :: Γ, i + 1, A, h =>
    generated_pack_weaken P Y _ (generated_var (Γ := Γ) (i := i) h)

set_option backward.isDefEq.respectTransparency false in
theorem generated_call (r : Φ) : ∀ {Γ : VCtx τ} {i : Nat} (h : At Γ i (instrSrc r)),
    Generated S (packedBoundArrow S (Paper.UnaryReturn.returnOnce_valueBranches
      (.op (f := r) (.var h) : Tm.HasType Γ (.op r (.var i)) (instrTrg r))).hasType)
  | [], _, h => by simp [At] at h
  | Y :: Γ, 0, h => by
    cases Option.some.inj h
    exact generated_pack_head P (Paper.UnaryReturn.returnOnce_valueBranches (.op (f := r) (.var (i := 0) rfl)))
      (generated_primitive_branchValue S r (.var (i := 0) rfl))
  | Y :: Γ, i + 1, h =>
    generated_pack_weaken P Y _ (generated_call r (Γ := Γ) (i := i) h)

set_option backward.isDefEq.respectTransparency false in
theorem generated_newestPair (Γ : VCtx τ) (A B : τ) :
    Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl
      (.pair (.var (Γ := B :: A :: Γ) (i := 1) rfl) (.var (i := 0) rfl)) : HasType (B :: A :: Γ)
        (.br 0 (.pair (.var 1) (.var 0)) : Region Φ) [Silmaril.product A B])) := by
  rw [pack_newestPair P A B]
  refine .comp ?_ (generated_branchValue _ (.inl (.var (i := 0) rfl)))
  have e := (Paper.Extension.Singleton.whiskerRight_map S
      (Paper.TypeCategory.ofRegion (CfgEta.TypeCategory.productSndBranches (Φ := Φ) (packedInputType Γ) A))).trans
    (congrArg (Paper.Extension.Singleton.projection S).map
      (Paper.TypeCategory.whiskerRight_ofRegion B (CfgEta.TypeCategory.productSndBranches (Φ := Φ) (packedInputType Γ) A)))
  have g := Generated.right (Seed := S) B (.snd (packedInputType Γ) A)
  rw [e] at g
  exact g

variable (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
  Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)

set_option backward.isDefEq.respectTransparency false in
include includePair in
/-- Every returned pair tree of calls on captured variables has a generated
packed arrow, at an arbitrary capture, in every presentation containing the
pair-return rule. -/
theorem generated_pack_of {Γ : VCtx τ} {t : Tm Φ} {A : τ} (h : CaptureCallTerm Γ t A) :
    Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl h.typed)) := by
  induction h with
  | var h => exact generated_var p h
  | call q h =>
    exact (generated_pack_return_iff P (.op (.var h)) _).2 (generated_call p q h)
  | @pair a b A B ha hb iha ihb =>
    have ta := ha.typed
    have tb := hb.typed
    have tbw := tb.rename (Ren.wk _ A)
    have inner : HasType (A :: _) (.let₁ (b.rename Nat.succ) (.br 0 (.pair (.var 1) (.var 0))) : Region Φ)
        [Silmaril.product A B] :=
      .let₁ tbw (.br rfl (.pair (.var (i := 1) rfl) (.var (i := 0) rfl)))
    have hseq : HasType _ (.let₁ a (.let₁ (b.rename Nat.succ) (.br 0 (.pair (.var 1) (.var 0)))) : Region Φ)
        [Silmaril.product A B] := .let₁ ta inner
    have eq : packedBoundArrow S (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl (Tm.HasType.pair ta tb)) =
        packedBoundArrow S hseq := by
      apply (pack_eq_iff P _ _).2
      apply toLeast P
      refine (bound P (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl (Tm.HasType.pair ta tb))).trans ?_
      exact .extra (Paper.UnaryReturn.returnOnce_valueBranches (.pair ta tb)).hasType hseq
        (Or.inr (includePair (.seq ta tb)))
    rw [eq]
    refine generated_pack_let P ta inner iha ?_
    refine generated_pack_let P tbw (.br rfl (.pair (.var (i := 1) rfl) (.var (i := 0) rfl))) ?_
      (generated_newestPair p _ A B)
    exact generated_pack_weaken P A _ ihb

/-- The specialization to the pair-return presentation. -/
theorem generated_pack {ε : Type w} [HasEff Φ ε] (pe : ε) {Γ : VCtx τ} {t : Tm Φ} {A : τ}
    (h : CaptureCallTerm Γ t A) :
    Generated (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Eqv (τ := τ) (Φ := Φ) pe)
      (packedBoundArrow (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Eqv (τ := τ) (Φ := Φ) pe) (HasType.br (L := [A]) (ℓ := 0) rfl h.typed)) :=
  generated_pack_of (presentation pe) (fun h => PairDestructureClosure.of_pairReturn pe h) h

section ExactValidity

variable {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {t t' : Tm Ψ} {A : Ty κ}

/-- At an arbitrary capture, completeness holds for returned pair trees of calls. -/
theorem eqv_iff_valid (h : CaptureCallTerm Γ t A) (h' : CaptureCallTerm Γ t' A) :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Eqv pe Γ (.br 0 t) (.br 0 t') [A] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid
        (HasType.br (L := [A]) (ℓ := 0) rfl h.typed) (HasType.br (L := [A]) (ℓ := 0) rfl h'.typed) :=
  PairDestructureClosure.eqv_iff_valid_of_generated pe _ _ (generated_pack pe h) (generated_pack pe h')

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedPairCallGeneration
