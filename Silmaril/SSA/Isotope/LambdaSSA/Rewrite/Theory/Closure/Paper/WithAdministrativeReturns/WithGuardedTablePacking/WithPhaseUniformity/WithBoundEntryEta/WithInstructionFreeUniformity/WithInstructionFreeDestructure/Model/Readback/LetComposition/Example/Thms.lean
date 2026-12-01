module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample

/-! # Two calls on distinct captures in both orders

Both orders are generated in the destructure closure. No pair-return rule is
used. The packed arrow of `firstThenSecond` retains the record and runs `p` on
`X` before `q` on `Y`. Over free codes, the repaired relation agrees with
`Valid` on the two orders.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.Example

open CategoryTheory
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε) (p q : Φ)

theorem firstThenSecond_typed : HasType [instrSrc q, instrSrc p] (firstThenSecond p q) [(instrTrg q : τ)] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample.firstThenSecond_typed p q

theorem secondThenFirst_typed : HasType [instrSrc q, instrSrc p] (secondThenFirst p q) [(instrTrg q : τ)] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample.secondThenFirst_typed p q

theorem firstThenSecond_generated :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (firstThenSecond_typed (τ := τ) p q)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample.firstThenSecond_generated pe p q

theorem secondThenFirst_generated :
    Generated (Eqv (τ := τ) (Φ := Φ) pe) (pack pe (secondThenFirst_typed (τ := τ) p q)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample.secondThenFirst_generated pe p q

/-- `p` on `X` is retained before `q` on `Y`. -/
theorem pack_firstThenSecond :
    pack pe (firstThenSecond_typed (τ := τ) p q) =
      ofRegion (Eqv pe) (retainRegion_typed (Γ := [instrSrc q, instrSrc p]) (.op (f := p) (.var (i := 1) rfl))) ≫
        ofRegion (Eqv pe) (retainRegion_typed (Γ := [instrTrg p, instrSrc q, instrSrc p]) (.op (f := q) (.var (i := 1) rfl))) ≫
          packedBoundArrow (Eqv pe) (HasType.br (L := [(instrTrg q : τ)]) (ℓ := 0) rfl
            (.var (Γ := [instrTrg q, instrTrg p, instrSrc q, instrSrc p]) (i := 0) rfl)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample.pack_firstThenSecond pe p q

theorem eqv_iff_valid {κ : Type 1} {Ψ : Type} [HasTy Ψ (Ty κ)] [HasEff Ψ ε] (p q : Ψ) :
    Eqv pe [instrSrc q, instrSrc p] (firstThenSecond p q) (secondThenFirst p q) [(instrTrg q : Ty κ)] ↔
      Valid (firstThenSecond_typed (τ := Ty κ) p q) (secondThenFirst_typed p q) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetCompositionExample.eqv_iff_valid pe p q

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition.Example
