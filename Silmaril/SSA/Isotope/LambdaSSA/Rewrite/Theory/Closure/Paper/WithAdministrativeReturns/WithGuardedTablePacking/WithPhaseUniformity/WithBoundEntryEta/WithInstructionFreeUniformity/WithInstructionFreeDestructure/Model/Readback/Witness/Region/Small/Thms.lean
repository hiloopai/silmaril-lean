module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.Cardinal.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackSmall

/-! # Reflection of the binary-let-return closure at small universes

With type codes and instructions in `Type`, the chosen model has objects in
`Type`, below the `Type 1` objects that the unchanged `Valid` quantifies
over. The generic `Values.Presented.ObjectLift` lifts only the objects,
keeps the homs, and transports exact `RegionDenotes` witnesses both ways.
With the chosen model's region-typing coherence at arbitrary type formers, it
instantiates `Valid` and returns to the original denotations. Per-witness
readback of those denotations then gives the iff with `Eqv`, at every exact
input context and ordered exit list. No free-code or generation premise is used.

The regression takes the cardinal codes `Card`, where `4` is both `2 × 2`
and `1 × 4`. The returned swap is typed through `2 × 2`, and the swapping
destructure region is typed through `1 × 4`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback

open Semantics.Categorical.Cardinal (Card code swapRegion swapRegion_typed)

universe w

section Small

variable {T Ψ : Type} [TypeFormers T] [HasTy Ψ T] {ε : Type w} [HasEff Ψ ε] (pe : ε)

/-- Completeness of the final closure for the unchanged `Valid` at small
universes and arbitrary type formers, with exact inputs and ordered exits. -/
theorem binaryLetReturn_eqv_iff_valid_small {Γ : VCtx T} {L : LCtx T} {r s : Region Ψ}
    (hr : HasType Γ r L) (hs : HasType Γ s L) :
    WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe Γ r s L ↔ Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackSmall.eqv_iff_valid_small pe hr hs

end Small

section Cardinal

variable {ε : Type w} [HasEff Empty ε] (pe : ε)

/-- The swapping destructure region, typed through `4 = 1 × 4`. -/
theorem braidRegion_typed_one_four :
    HasType [code 4] (Paper.TypeCategory.braidRegion : Region Empty) [code 4] :=
  .let₂ (A := code 1) (B := code 4) (.var rfl)
    (.br rfl (show Tm.HasType _ (.pair (.var 0) (.var 1)) (Silmaril.product (code 4) (code 1)) from
      .pair (.var rfl) (.var rfl)))

/-- At the nonfree small codes `Card`, the returned swap (typed through
`2 × 2`) and the swapping destructure region (typed through `1 × 4`) are
equivalent exactly when they are valid. -/
theorem cardSwap_eqv_iff_valid :
    WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe [code 4] swapRegion Paper.TypeCategory.braidRegion [code 4] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid swapRegion_typed braidRegion_typed_one_four :=
  binaryLetReturn_eqv_iff_valid_small pe swapRegion_typed braidRegion_typed_one_four

end Cardinal

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback
