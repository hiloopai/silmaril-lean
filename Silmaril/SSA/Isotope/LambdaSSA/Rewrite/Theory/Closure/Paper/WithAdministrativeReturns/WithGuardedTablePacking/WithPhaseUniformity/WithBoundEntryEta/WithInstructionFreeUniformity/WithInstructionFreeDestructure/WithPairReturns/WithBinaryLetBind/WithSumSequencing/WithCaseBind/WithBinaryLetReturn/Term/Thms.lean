module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Term.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration

/-! # Generated packed returns of every term

Generation of `br 0 a` at `[A]` follows by induction on `Tm.HasType`.
Each former reduces its return to region equations that evaluate every
subterm once, in order:

* `var`: the record projection.
* `unit`: the unpacked singleton value return, by native `caseInl` and
  value substitution.
* `op` on a computed operand: `WithAdministrativeReturns.let₁_op`, then
  packed unary let and a call on the newest capture.
* term-level `let₁`: `WithAdministrativeReturns.let₁_let₁`, then packed
  unary let.
* `pair`, `inl`, `inr`, `abort`: the pair-return and sum-sequencing seeds.
* term-level `case`: `WithAdministrativeReturns.let₁_case`, then packed
  region case through the case-to-bind seed.
* term-level `let₂`: the new binary-let return fusion seed, then packed
  region binary let through the binary-let binding seed.

The `op`, `let₁` and `case` equations are in the base closure of every
presentation. With branches at any exit, every CFG-free region with arbitrary
terms is generated as well. Only local `cfg` regions remain outside.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn

open Paper.Extension.Singleton (packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

section Generic

variable {pe : ε} (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe)

/-- The administrative-return base is contained in every presentation. -/
theorem of_administrative {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Paper.WithAdministrativeReturns.Eqv pe Γ r s L) : p.Eqv Γ r s L :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.of_administrative p h

theorem generated_unit {Γ : VCtx τ} :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.unit]) (ℓ := 0) rfl (.unit (Γ := Γ)) :
      HasType Γ (.br 0 .unit : Region Φ) [Silmaril.unit])) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_unit p

theorem generated_op {Γ : VCtx τ} {a : Tm Φ} (q : Φ) (ha : Tm.HasType Γ a (instrSrc q))
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [instrSrc q]) (ℓ := 0) rfl ha))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [instrTrg q]) (ℓ := 0) rfl (.op (f := q) ha))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_op p q ha ga

theorem generated_let₁ {Γ : VCtx τ} {A D : τ} {a b : Tm Φ} (ha : Tm.HasType Γ a A) (hb : Tm.HasType (A :: Γ) b D)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl ha)))
    (gb : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [D]) (ℓ := 0) rfl hb))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [D]) (ℓ := 0) rfl (.let₁ ha hb))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_let₁ p ha hb ga gb

theorem generated_case
    (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
      Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)
    {Γ : VCtx τ} {A B D : τ} {e l r : Tm Φ} (he : Tm.HasType Γ e (Silmaril.coprod A B))
    (hl : Tm.HasType (A :: Γ) l D) (hr : Tm.HasType (B :: Γ) r D)
    (ge : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl he)))
    (gl : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [D]) (ℓ := 0) rfl hl)))
    (gr : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [D]) (ℓ := 0) rfl hr))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [D]) (ℓ := 0) rfl (.case he hl hr))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_case p includeCaseBind he hl hr ge gl gr

theorem generated_let₂
    (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Step Δ r s K → p.Eqv Δ r s K)
    (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
    {Γ : VCtx τ} {A B D : τ} {a b : Tm Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hb : Tm.HasType (B :: A :: Γ) b D)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)))
    (gb : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [D]) (ℓ := 0) rfl hb))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [D]) (ℓ := 0) rfl (.let₂ ha hb))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_let₂ p includeLet₂Return includeBind ha hb ga gb

variable
  (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)
  (includeLet₂Return : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Step Δ r s K → p.Eqv Δ r s K)
  (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)
  (includePair : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
    Paper.WithPairReturns.Step Δ r s K → p.Eqv Δ r s K)
  (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)

include includeCaseBind includeLet₂Return includeBind includePair includeSum

/-- Every exactly typed term, at any capture, has a generated packed return
in every presentation containing the five opt-in rules. -/
theorem generated_pack_term_of {Γ : VCtx τ} {a : Tm Φ} {A : τ} (ha : Tm.HasType Γ a A) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl ha)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_pack_of p includeCaseBind includeLet₂Return includeBind includePair includeSum ha

/-- Every exactly typed CFG-free region, with arbitrary terms, at any capture
and ordered exit list, has a generated packed arrow. -/
theorem generated_pack_cfgFree_of {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L)
    (hc : CfgFree r) : Generated p.Eqv (packedBoundArrow p.Eqv hr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_pack_cfgFree_of p includeCaseBind includeLet₂Return includeBind includePair includeSum hr hc

end Generic

theorem generated_pack_term (pe : ε) {Γ : VCtx τ} {a : Tm Φ} {A : τ} (ha : Tm.HasType Γ a A) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (HasType.br (L := [A]) (ℓ := 0) rfl ha)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_pack pe ha

theorem generated_pack_cfgFree (pe : ε) {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L)
    (hc : CfgFree r) : Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe hr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration.generated_pack_cfgFree pe hr hc

/-- Completeness for returns of arbitrary exactly typed terms. -/
theorem eqv_iff_valid_of_terms (pe : ε) {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε]
    {Γ : VCtx (Ty κ)} {a b : Tm Ψ} {A : Ty κ} (ha : Tm.HasType Γ a A) (hb : Tm.HasType Γ b A) :
    Eqv pe Γ (.br 0 a) (.br 0 b) [A] ↔
      Valid (HasType.br (L := [A]) (ℓ := 0) rfl ha) (HasType.br (L := [A]) (ℓ := 0) rfl hb) :=
  eqv_iff_valid_of_generated pe _ _ (generated_pack_term pe ha) (generated_pack_term pe hb)

/-- Completeness for CFG-free regions with arbitrary terms, at any capture
and ordered exit list. -/
theorem eqv_iff_valid_of_cfgFree (pe : ε) {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε]
    {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ} (hr : HasType Γ r L) (hs : HasType Γ s L)
    (cr : CfgFree r) (cs : CfgFree s) :
    Eqv pe Γ r s L ↔ Valid hr hs :=
  eqv_iff_valid_of_generated pe hr hs (generated_pack_cfgFree pe hr cr) (generated_pack_cfgFree pe hs cs)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn
