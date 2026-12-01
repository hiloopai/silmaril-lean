module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Term.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumGeneration
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PairTermClosure

/-! # Packed generation of every returned term and every CFG-free region -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure (unpacked)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn (CfgFree)
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated generated_branchValue)
open PackedLetComposition
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

section Generic

variable {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "J" => Paper.Extension.Eqv (fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L)

/-- The administrative-return base is contained in every presentation. -/
theorem of_administrative {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Paper.WithAdministrativeReturns.Eqv pe Γ r s L) : S Γ r s L :=
  p.of_joined (h.mapSeed fun e => Or.inl (Or.inl (Or.inl e)))

/-- Generation transports along the presented relation. -/
theorem generated_of_eqv {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ} (hr : HasType Γ r L) (hs : HasType Γ s L)
    (h : S Γ r s L) (g : Generated S (packedBoundArrow S hs)) : Generated S (packedBoundArrow S hr) :=
  ((pack_eq_iff p hr hs).2 h).symm ▸ g

/-- A once-bound return is generated when the plain return is. -/
theorem generated_bound {Γ : VCtx τ} {D : τ} {b : Tm Φ} (hb : Tm.HasType Γ b D)
    (g : Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl hb))) :
    Generated S (packedBoundArrow S (HasType.let₁ hb (.br (L := [D]) (ℓ := 0) rfl (.var (i := 0) rfl)))) :=
  generated_of_eqv p _ _ (toLeast p (bound p (HasType.br (L := [D]) (ℓ := 0) rfl hb)).symm) g

/-- A return is related to anything its once-bound return is related to. -/
theorem returned {Γ : VCtx τ} {D : τ} {b : Tm Φ} {s : Region Φ} (hb : Tm.HasType Γ b D) (hs : HasType Γ s [D])
    (h : S Γ (.let₁ b (.br 0 (.var 0))) s [D]) : S Γ (.br 0 b) s [D] :=
  toLeast p ((bound p (HasType.br (L := [D]) (ℓ := 0) rfl hb)).trans
    (.extra (.let₁ hb (.br rfl (.var (i := 0) rfl))) hs (Or.inr h)))

set_option backward.isDefEq.respectTransparency false in
/-- Returning `unit` at any capture is generated: it is the unpacked form of
the singleton value return `br 0 (inl unit)`, by native `caseInl` and value
substitution. -/
theorem generated_unit {Γ : VCtx τ} :
    Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.unit]) (ℓ := 0) rfl (.unit (Γ := Γ)) :
      HasType Γ (.br 0 .unit : Region Φ) [Silmaril.unit])) := by
  have hv : Tm.BranchValue [packedInputType Γ] (.inl .unit : Tm Φ) (packedExitType [(Silmaril.unit : τ)]) :=
    .inl .unit
  have hq : ValueBranches [packedInputType Γ] (.br 0 (.inl .unit) : Region Φ) [packedExitType [(Silmaril.unit : τ)]] :=
    .br rfl hv
  have hUx : HasType [packedExitType [(Silmaril.unit : τ)]] (unpackExits [(Silmaril.unit : τ)] : Region Φ)
      [Silmaril.unit] := unpackExits_hasType [] [Silmaril.unit]
  have hθ : Tm.Subst.HasType [packedExitType [(Silmaril.unit : τ)]] Γ (fun _ => (.inl .unit : Tm Φ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact .inl .unit
    | succ i => simp [At] at hi
  have e : unpacked Γ [(Silmaril.unit : τ)] (.br 0 (.inl .unit) : Region Φ) =
      (unpackExits [(Silmaril.unit : τ)] : Region Φ).substVars (fun _ => .inl .unit) := by
    change ((unpackExits [(Silmaril.unit : τ)] : Region Φ).substVars (Tm.singleSubst (.inl .unit))).substVars
      (Tm.singleSubst (packedInputValue Γ)) = _
    rw [Region.substVars_comp, singleton_substVars hUx]
    rfl
  have hr : HasType (Silmaril.empty :: Γ)
      ((((unpackExits ([] : LCtx τ)) : Region Φ).renameLabels Nat.succ).substVars (Tm.liftSubst fun _ => .inl .unit))
      [Silmaril.unit] :=
    ((unpackExits_hasType [packedExitType [(Silmaril.unit : τ)]] ([] : LCtx τ)).renameLabels
      (fun _ _ hi => by simp [At] at hi)).substVars (hθ.lift Silmaril.empty)
  rw [pack_eq_of_unpacked p _ hq ?_]
  · exact generated_branchValue S hv
  rw [e]
  exact ((Paper.Extension.Eqv.paper (.cfgEta (.native (.base (.caseInl (B := Silmaril.empty) .unit
    (.br rfl (.var (i := 0) rfl)) hr))))).trans
    (.paper (.cfgEta (.native (.letValue .unit (.br (L := [Silmaril.unit]) rfl (.var (i := 0) rfl))))))).symm

/-- A call on a computed operand evaluates the operand once, then calls. -/
theorem generated_op {Γ : VCtx τ} {a : Tm Φ} (q : Φ) (ha : Tm.HasType Γ a (instrSrc q))
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [instrSrc q]) (ℓ := 0) rfl ha))) :
    Generated S (packedBoundArrow S (HasType.br (L := [instrTrg q]) (ℓ := 0) rfl (.op (f := q) ha))) := by
  have inner : HasType (instrSrc q :: Γ) (.let₁ (.op q (.var 0)) (.br 0 (.var 0)) : Region Φ) [instrTrg q] :=
    (Paper.UnaryReturn.returnOnce_valueBranches (.op (f := q) (.var (i := 0) rfl))).hasType
  have hs : HasType Γ (.let₁ a (.let₁ (.op q (.var 0)) (.br 0 (.var 0))) : Region Φ) [instrTrg q] := .let₁ ha inner
  refine generated_of_eqv p _ hs (returned p (.op (f := q) ha) hs
    (of_administrative p (Paper.WithAdministrativeReturns.let₁_op pe q ha (.br rfl (.var (i := 0) rfl))))) ?_
  exact generated_pack_let p ha inner ga (PackedPairCallGeneration.generated_call p q (i := 0) rfl)

/-- A term-level unary let evaluates its bound term once, then its body. -/
theorem generated_let₁ {Γ : VCtx τ} {A D : τ} {a b : Tm Φ} (ha : Tm.HasType Γ a A) (hb : Tm.HasType (A :: Γ) b D)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl ha)))
    (gb : Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl hb))) :
    Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl (.let₁ ha hb))) := by
  have inner : HasType (A :: Γ) (.let₁ b (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hb (.br rfl (.var (i := 0) rfl))
  refine generated_of_eqv p _ (.let₁ ha inner) (returned p (.let₁ ha hb) (.let₁ ha inner)
    (of_administrative p (Paper.WithAdministrativeReturns.let₁_let₁ pe ha hb (.br rfl (.var (i := 0) rfl))))) ?_
  exact generated_pack_let p ha inner ga (generated_bound p hb gb)

variable (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
  Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)

include includeCaseBind in
/-- A term-level case evaluates its scrutinee once, then returns from the selected arm. -/
theorem generated_case {Γ : VCtx τ} {A B D : τ} {e l r : Tm Φ} (he : Tm.HasType Γ e (Silmaril.coprod A B))
    (hl : Tm.HasType (A :: Γ) l D) (hr : Tm.HasType (B :: Γ) r D)
    (ge : Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl he)))
    (gl : Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl hl)))
    (gr : Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl hr))) :
    Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl (.case he hl hr))) := by
  have il : HasType (A :: Γ) (.let₁ l (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hl (.br rfl (.var (i := 0) rfl))
  have ir : HasType (B :: Γ) (.let₁ r (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hr (.br rfl (.var (i := 0) rfl))
  refine generated_of_eqv p _ (.case he il ir) (returned p (.case he hl hr) (.case he il ir)
    (of_administrative p (Paper.WithAdministrativeReturns.let₁_case pe he hl hr (.br rfl (.var (i := 0) rfl))))) ?_
  exact PackedCaseComposition.generated_pack_case p includeCaseBind he il ir ge (generated_bound p hl gl)
    (generated_bound p hr gr)

variable (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
  Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Step Δ r s K → p.Eqv Δ r s K)
  (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)

include includeLet₂Return includeBind in
/-- A term-level binary let evaluates its pair once, then its body on the fields. -/
theorem generated_let₂ {Γ : VCtx τ} {A B D : τ} {a b : Tm Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hb : Tm.HasType (B :: A :: Γ) b D)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)))
    (gb : Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl hb))) :
    Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl (.let₂ ha hb))) := by
  have inner : HasType (B :: A :: Γ) (.let₁ b (.br 0 (.var 0)) : Region Φ) [D] := .let₁ hb (.br rfl (.var (i := 0) rfl))
  refine generated_of_eqv p _ (.let₂ ha inner) (returned p (.let₂ ha hb) (.let₂ ha inner)
    (includeLet₂Return (.fuse rfl ha hb))) ?_
  exact PackedLet2Composition.generated_pack_let₂ p includeBind ha inner ga (generated_bound p hb gb)

variable (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
  (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)

include includePair includeSum includeBind includeCaseBind includeLet₂Return in
/-- Every exactly typed term, at any capture, has a generated packed return. -/
theorem generated_pack_of {Γ : VCtx τ} {a : Tm Φ} {A : τ} (ha : Tm.HasType Γ a A) :
    Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl ha)) := by
  induction ha with
  | var h => exact PackedPairCallGeneration.generated_var p h
  | op ha iha => exact generated_op p _ ha iha
  | let₁ ha hb iha ihb => exact generated_let₁ p ha hb iha ihb
  | pair ha hb iha ihb => exact PackedSumGeneration.generated_pack_pair p includePair ha hb iha ihb
  | unit => exact generated_unit p
  | let₂ ha hb iha ihb => exact generated_let₂ p includeLet₂Return includeBind ha hb iha ihb
  | inl ha iha => exact PackedSumComposition.generated_pack_inl p includeSum ha iha
  | inr ha iha => exact PackedSumComposition.generated_pack_inr p includeSum ha iha
  | case he hl hr ihe ihl ihr => exact generated_case p includeCaseBind he hl hr ihe ihl ihr
  | abort ha iha => exact PackedSumComposition.generated_pack_abort p includeSum (L := [_]) rfl ha iha

include includePair includeSum includeBind includeCaseBind includeLet₂Return in
/-- Every exactly typed CFG-free region, with arbitrary terms, at any
capture and ordered exit list, has a generated packed arrow. -/
theorem generated_pack_cfgFree_of {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) (hc : CfgFree r) :
    Generated S (packedBoundArrow S hr) := by
  induction hc generalizing Γ L with
  | br ℓ a =>
    cases hr with
    | br hℓ ha =>
      exact PackedCaseComposition.generated_pack_br p hℓ ha
        (generated_pack_of p includeCaseBind includeLet₂Return includeBind includePair includeSum ha)
  | let₁ a _ ih =>
    cases hr with
    | let₁ ha hr =>
      exact generated_pack_let p ha hr
        (generated_pack_of p includeCaseBind includeLet₂Return includeBind includePair includeSum ha) (ih hr)
  | let₂ a _ ih =>
    cases hr with
    | let₂ ha hr =>
      exact PackedLet2Composition.generated_pack_let₂ p includeBind ha hr
        (generated_pack_of p includeCaseBind includeLet₂Return includeBind includePair includeSum ha) (ih hr)
  | case a _ _ ihl ihr =>
    cases hr with
    | case ha hl hr =>
      exact PackedCaseComposition.generated_pack_case p includeCaseBind ha hl hr
        (generated_pack_of p includeCaseBind includeLet₂Return includeBind includePair includeSum ha) (ihl hl) (ihr hr)

end Generic

theorem generated_pack (pe : ε) {Γ : VCtx τ} {a : Tm Φ} {A : τ} (ha : Tm.HasType Γ a A) :
    Generated (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv (τ := τ) (Φ := Φ) pe)
      (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack pe (HasType.br (L := [A]) (ℓ := 0) rfl ha)) :=
  generated_pack_of (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation pe) (PairTermClosure.of_caseBind pe)
    (PairTermClosure.of_let₂Return pe) (PairTermClosure.of_bind pe) (PairTermClosure.of_pairReturn pe)
    (PairTermClosure.of_sum pe) ha

theorem generated_pack_cfgFree (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L)
    (hc : CfgFree r) :
    Generated (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv (τ := τ) (Φ := Φ) pe) (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.pack pe hr) :=
  generated_pack_cfgFree_of (Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation pe) (PairTermClosure.of_caseBind pe)
    (PairTermClosure.of_let₂Return pe) (PairTermClosure.of_bind pe) (PairTermClosure.of_pairReturn pe)
    (PairTermClosure.of_sum pe) hr hc

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration
