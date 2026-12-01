module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition

/-! # Packed computed injections and empty elimination at arbitrary captures

In every presentation of the least closure, a region that reads only the
newest capture, with an arbitrary ordered exit list, is the record's second
projection followed by its tagged singleton form. If the presentation
contains the sum-sequencing rules, generation is closed under computed
`inl`, computed `inr`, and empty elimination at any exit of any ordered exit
list. Each operand is evaluated once by packed unary let.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

open CategoryTheory
open Paper.Extension.Singleton (ofRegion packedBoundArrow productSnd)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] {pe : ε}
  (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe) {Γ : VCtx τ} {L : LCtx τ}

theorem headExits_typed {Y : τ} {q : Region Φ} (hq : HasType [Y] q L) : HasType (Y :: Γ) q L :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition.headExits_typed hq

theorem pack_headExits {Y : τ} {q : Region Φ} (hq : ValueBranches [Y] q L) :
    packedBoundArrow p.Eqv (headExits_typed (Γ := Γ) hq.hasType) =
      productSnd p.Eqv (packedInputType Γ) Y ≫ ofRegion p.Eqv hq.packExits :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition.pack_headExits p hq

variable (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
  WithPairReturns.WithBinaryLetBind.WithSumSequencing.Step Δ r s K → p.Eqv Δ r s K)

include includeSum in
theorem generated_pack_inl {A B : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl ha))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inl ha))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition.generated_pack_inl p includeSum ha ga

include includeSum in
theorem generated_pack_inr {A B : τ} {a : Tm Φ} (ha : Tm.HasType Γ a B)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [B]) (ℓ := 0) rfl ha))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inr ha))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition.generated_pack_inr p includeSum ha ga

include includeSum in
theorem generated_pack_abort {i : Nat} {D : τ} {a : Tm Φ} (hi : At L i D) (ha : Tm.HasType Γ a Silmaril.empty)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.empty]) (ℓ := 0) rfl ha))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br hi (.abort ha) : HasType Γ (.br i (.abort a)) L)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition.generated_pack_abort p includeSum hi ha ga

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition
