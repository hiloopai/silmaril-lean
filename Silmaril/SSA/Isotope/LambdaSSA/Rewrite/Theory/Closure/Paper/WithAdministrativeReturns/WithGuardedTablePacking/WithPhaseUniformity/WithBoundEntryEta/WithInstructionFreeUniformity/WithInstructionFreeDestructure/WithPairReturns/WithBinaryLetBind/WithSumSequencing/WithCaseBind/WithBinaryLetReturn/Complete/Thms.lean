module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Term.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Cfg.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionGeneration

/-! # Completeness of the binary-let-return closure for every exactly typed region

Packed generation holds for every exactly typed region, by induction on
`Region.HasType`. Branches, unary and binary let and case use packed
composition with term generation. A local CFG of any arity, with arbitrarily
nested CFGs in its entry and rows, uses the CFG step from the entry and every
row; the zero-block case is native `cfgZero`.

Hence, at free type codes `Ty κ` with `κ : Type 1` and instructions in
`Type`, the opt-in `WithCaseBind.WithBinaryLetReturn` relation coincides with
the unchanged `Valid` at every exactly typed pair, with no generation premise.

Scope: this is one opt-in closure, at free codes and these universes. Arbitrary
`TypeFormers` and small codes are not covered, and no default changes.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

open Paper.Extension.Singleton (packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

/-- Every presentation containing the five opt-in rules generates the packed
arrow of every exactly typed region, at any capture and ordered exit list. -/
theorem generated_pack_region_of {pe : ε} (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)
    (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
      Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)
    (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Step Δ r s K → p.Eqv Δ r s K)
    (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
    (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
      Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
    (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)
    {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    Generated p.Eqv (packedBoundArrow p.Eqv hr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionGeneration.generated_pack_of p includeCaseBind
    includeLet₂Return includeBind includePair includeSum hr

/-- Every exactly typed region has a generated packed arrow. -/
theorem generated_pack_region (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe hr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionGeneration.generated_pack pe hr

/-- Completeness: at free type codes, the opt-in relation is exactly the
unchanged `Valid` at every exactly typed pair. -/
theorem eqv_iff_valid (pe : ε) {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε]
    {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ} (hr : HasType Γ r L) (hs : HasType Γ s L) :
    Eqv pe Γ r s L ↔ Valid hr hs :=
  eqv_iff_valid_of_generated pe hr hs (generated_pack_region pe hr) (generated_pack_region pe hs)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn
