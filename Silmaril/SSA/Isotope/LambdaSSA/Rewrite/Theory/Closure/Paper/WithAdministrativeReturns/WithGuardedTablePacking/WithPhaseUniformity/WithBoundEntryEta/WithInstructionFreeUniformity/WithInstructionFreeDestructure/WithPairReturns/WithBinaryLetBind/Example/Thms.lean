module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.Generation.Capture.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Destructure.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example

/-! # Generated binary let over a pair of effectful calls

In the binary-let binding closure, `letTwo` is generated. Its packed arrow
retains the pair of calls once, reassociates the record, and runs the body.
The body returns the second field, the first field and the older capture in
that order. `sequenced` is also generated. Over free codes the extension
agrees with `Valid` on the two regions.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Example

open CategoryTheory
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε)

/-- Generation is closed under binary let at arbitrary captures and exits. -/
theorem generated_pack_let₂ {Γ : VCtx τ} {L : LCtx τ} {A B : τ} {a : Tm Φ} {r : Region Φ}
    (ha : Tm.HasType Γ a (Silmaril.product A B)) (hr : HasType (B :: A :: Γ) r L)
    (ga : Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)))
    (gr : Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe hr)) :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (HasType.let₂ ha hr)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example.generated_pack_let₂ pe ha hr ga gr

variable (p q : Φ)

theorem letTwo_typed :
    HasType [instrSrc q, instrSrc p] (letTwo p q) [(Silmaril.product (instrTrg q) (Silmaril.product (instrTrg p) (instrSrc p)) : τ)] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example.letTwo_typed p q

theorem sequenced_typed :
    HasType [instrSrc q, instrSrc p] (sequenced p q) [(Silmaril.product (instrTrg q) (Silmaril.product (instrTrg p) (instrSrc p)) : τ)] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example.sequenced_typed p q

theorem letTwo_generated : Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (letTwo_typed (τ := τ) p q)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example.letTwo_generated pe p q

theorem sequenced_generated : Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (sequenced_typed (τ := τ) p q)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example.sequenced_generated pe p q

theorem scrutinee_typed :
    Tm.HasType [instrSrc q, instrSrc p] (.pair (.op p (.var 1)) (.op q (.var 0)) : Tm Φ)
      (Silmaril.product (instrTrg p) (instrTrg q) : τ) :=
  .pair (.op (.var (i := 1) rfl)) (.op (.var (i := 0) rfl))

/-- The pair of calls is retained once before reassociation and the body. -/
theorem pack_letTwo :
    pack pe (letTwo_typed (τ := τ) p q) =
      ofRegion (Eqv pe) (LetComposition.retainRegion_typed (scrutinee_typed (τ := τ) p q)) ≫
        ofRegion (Eqv pe) (Paper.TypeCategory.unassociate_typed (Φ := Φ)
          (packedInputType [instrSrc q, (instrSrc p : τ)]) (instrTrg p) (instrTrg q)) ≫
          packedBoundArrow (Eqv pe) (HasType.br (L := [(Silmaril.product (instrTrg q)
            (Silmaril.product (instrTrg p) (instrSrc p)) : τ)]) (ℓ := 0) rfl
            (.pair (.var (i := 0) rfl) (.pair (.var (i := 1) rfl) (.var (i := 3) rfl)) :
              Tm.HasType [instrTrg q, instrTrg p, instrSrc q, (instrSrc p : τ)] (.pair (.var 0) (.pair (.var 1) (.var 3)) : Tm Φ) _)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example.pack_letTwo pe p q

theorem eqv_iff_valid {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε] (p q : Ψ) :
    Eqv pe [instrSrc q, instrSrc p] (letTwo p q) (sequenced p q)
        [(Silmaril.product (instrTrg q) (Silmaril.product (instrTrg p) (instrSrc p)) : Ty κ)] ↔
      Valid (letTwo_typed (τ := Ty κ) p q) (sequenced_typed p q) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Example.eqv_iff_valid pe p q

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.Example
