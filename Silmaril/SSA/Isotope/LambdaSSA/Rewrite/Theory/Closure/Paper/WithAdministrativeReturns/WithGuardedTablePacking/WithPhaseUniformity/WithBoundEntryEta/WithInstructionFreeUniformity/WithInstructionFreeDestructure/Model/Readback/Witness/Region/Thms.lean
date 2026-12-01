module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Term.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Cardinal.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg

/-! # Per-witness readback of every region, coherence and reflection

A nonempty local CFG witness reads back from its entry and row witnesses at
any capture and ordered exit list, whatever local label family the witness
chose (`regionReadback_cfg`). The proof compares `pack_cfg` with the chosen
witness in four steps:

- maps out of a record beside a packed exit sum are determined by the
  whiskered exit tags;
- the packed route after the ordered exit encoding is the chosen
  local/outer label split, distributed over the record;
- the chosen contextual loop is transported along the label encoding by
  `iterateChosen` naturality and iso-uniformity;
- each packed row step is the chosen loop step on that row's collective
  restriction.

The empty table reduces to its entry by native `cfgZero`. With the term, branch,
let, binary let and case steps, every exact region witness reads back
(`regionReadback_region`). The chosen model of every presentation with the
distributor fact and the five opt-in rules is then region-typing coherent at
arbitrary type formers.

For the final `WithBinaryLetReturn` closure this gives the iff between `Eqv`
and the unchanged `Valid` at `T : Type 1` and `Ψ : Type`, with arbitrary
`TypeFormers`, exact inputs and ordered exits, and no premise. Small
universes still go through the separate object-lift transport.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Semantics.Categorical

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)
  (d : Values.Presented.DistributorReturns p)

set_option hygiene false in
local notation "inc" => Values.Presented.inclusion p
set_option hygiene false in
local notation "M" => Values.Presented.typeModel p

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided
local instance : Fact (Paper.Extension.Singleton.StructuralValues.IncludesUnitEta p.Eqv) := ⟨p.includesUnitEta⟩
attribute [local instance] Paper.Extension.Singleton.StructuralValues.computationPremonoidal
  Paper.Extension.Singleton.StructuralValues.computationSymmetric
  Paper.Extension.Singleton.StructuralValues.computationDistributive
  Paper.Extension.Singleton.guardedIteration Paper.Extension.Singleton.guardedElgot

include d in
/-- A nonempty local CFG witness reads back from its entry and row witnesses. -/
theorem regionReadback_cfg {Γ : VCtx τ} {L : LCtx τ} {n : Nat} (R : Fin (n + 1) → τ) {e : Region Φ}
    {b : Fin (n + 1) → Region Φ} (he : HasType Γ e (List.ofFn R ++ L))
    (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L))
    {fe : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ L))}
    {fb : ∀ i, (inc).obj (ctxObj (M) (R i :: Γ)) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ L))}
    {collective : (inc).obj (ctxObj (M) Γ ⊗ finiteLabelObj (M) R) ⟶ (inc).obj (labelObj (M) (List.ofFn R ++ L))}
    (re : RegionReadback p he fe) (rb : ∀ i, RegionReadback p (hb i) (fb i))
    (restrict : ∀ i, (inc).map ((𝟙 (ctxObj (M) Γ)) ⊗ₘ finiteLabelInject (M) R i) ≫ collective = fb i) :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    RegionReadback p (HasType.cfg R he hb)
      (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.caseWithContext (inc)
        (fe ≫ (inc).map (labelAppendSplit (M) (List.ofFn R) L))
        ((inc).map (CartesianMonoidalCategory.snd (ctxObj (M) Γ) (labelObj (M) L)))
        (Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.contextualLoop (inc)
          ((inc).map ((𝟙 (ctxObj (M) Γ)) ⊗ₘ labelObjToFinite (M) R) ≫ collective ≫
            (inc).map (labelAppendSplit (M) (List.ofFn R) L)))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg.regionReadback_cfg p d R he hb re rb restrict

variable (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)
  (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
  (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Step Δ r s K → p.Eqv Δ r s K)
  (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
  (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- Every exact region witness of the chosen model reads back. -/
theorem regionReadback_region {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} {hr : HasType Γ r L}
    {f : (inc).obj (ctxObj (M) Γ) ⟶ (inc).obj (labelObj (M) L)} :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    letI := Values.Presented.instructions p
    RegionDenotes (inc) (M) hr f → RegionReadback p hr f :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg.regionReadback_region p d includeSum includeBind includeLet₂Return includePair includeCaseBind

include d includeSum includeBind includeLet₂Return includePair includeCaseBind in
/-- The chosen model is region-typing coherent at arbitrary type formers. -/
theorem regionTypingCoherent :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    letI := Values.Presented.instructions p
    RegionTypingCoherent (Φ := Φ) (inc) (M) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg.regionTypingCoherent p d includeSum includeBind includeLet₂Return includePair includeCaseBind

section BinaryLetReturn

variable (pe₀ : ε)

local instance : Fact (Paper.Extension.Singleton.StructuralValues.IncludesUnitEta
    (WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation (τ := τ) (Φ := Φ) pe₀).Eqv) := ⟨WithInstructionFreeUniformity.Presentation.includesUnitEta _⟩

set_option hygiene false in
local notation "P" => WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation (τ := τ) (Φ := Φ) pe₀
set_option hygiene false in
local notation "dP" => Cardinal.binaryLetReturn_distributorReturns (τ := τ) (Φ := Φ) pe₀

/-- The chosen model of the final closure is region-typing coherent at
arbitrary type formers. -/
theorem binaryLetReturn_regionTypingCoherent :
    letI := Values.Presented.valueDistributive (P) (dP)
    letI := Values.Presented.strongElgotOfDistributorReturns (P) (dP)
    letI := Values.Presented.instructions (P)
    RegionTypingCoherent (Φ := Φ) (Values.Presented.inclusion (P)) (Values.Presented.typeModel (P)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg.binaryLetReturn_regionTypingCoherent pe₀

end BinaryLetReturn

section ExactValidity

variable {T : Type 1} [TypeFormers T] {Ψ : Type} [HasTy Ψ T] {ε' : Type w} [HasEff Ψ ε'] (pe₁ : ε')
  {Γ : VCtx T} {L : LCtx T} {r s : Region Ψ}

/-- Completeness of the final binary-let-return closure for the unchanged
`Valid` at arbitrary type formers, at the advertised universes. -/
theorem binaryLetReturn_eqv_iff_valid (hr : HasType Γ r L) (hs : HasType Γ s L) :
    WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe₁ Γ r s L ↔ Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg.eqv_iff_valid pe₁ hr hs

end ExactValidity

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback
