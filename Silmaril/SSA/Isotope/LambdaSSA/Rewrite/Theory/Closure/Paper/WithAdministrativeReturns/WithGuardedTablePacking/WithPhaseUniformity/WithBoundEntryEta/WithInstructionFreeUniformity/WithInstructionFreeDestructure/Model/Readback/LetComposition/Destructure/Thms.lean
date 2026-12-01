module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Tensor.Associator.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BinaryLetBind.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition

/-! # Packed product destructuring at arbitrary captures

In every presentation of the least closure, destructuring the newest product
capture at `A × B :: Γ` is the inverse associator of the record
`packedInputType Γ × (A × B)`, followed by the packed body at `B :: A :: Γ`.
The inverse associator is generated. If the presentation contains the
binary-let binding rule, `let₂ a r` packs to the retaining evaluation of `a`,
the inverse associator, and the packed body.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

open CategoryTheory
open Silmaril.DeBruijn (lift)
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] {pe : ε}
  (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe) {Γ : VCtx τ} {L : LCtx τ}

theorem destructured_typed {A B : τ} {r : Region Φ} (hr : HasType (B :: A :: Γ) r L) :
    HasType (Silmaril.product A B :: Γ) (.let₂ (.var 0) (r.renameVars (lift (lift Nat.succ)))) L :=
  .let₂ (.var (i := 0) rfl) (hr.renameVars (((Ren.wk Γ (Silmaril.product A B)).lift A).lift B))

theorem pack_destructHead {A B : τ} {r : Region Φ} (hr : HasType (B :: A :: Γ) r L) :
    packedBoundArrow p.Eqv (destructured_typed hr) =
      ofRegion p.Eqv (Paper.TypeCategory.unassociate_typed (Φ := Φ) (packedInputType Γ) A B) ≫
        packedBoundArrow p.Eqv hr :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition.pack_destructHead p hr

theorem generated_unassociate (X A B : τ) :
    Generated p.Eqv (ofRegion p.Eqv (Paper.TypeCategory.unassociate_typed (Φ := Φ) X A B)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition.generated_unassociate p X A B

theorem generated_pack_destructHead {A B : τ} {r : Region Φ} (hr : HasType (B :: A :: Γ) r L)
    (g : Generated p.Eqv (packedBoundArrow p.Eqv hr)) :
    Generated p.Eqv (packedBoundArrow p.Eqv (destructured_typed hr)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition.generated_pack_destructHead p hr g

variable (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)

include includeBind in
theorem pack_let₂ {A B : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hr : HasType (B :: A :: Γ) r L) :
    packedBoundArrow p.Eqv (HasType.let₂ ha hr) =
      ofRegion p.Eqv (retainRegion_typed ha) ≫
        ofRegion p.Eqv (Paper.TypeCategory.unassociate_typed (Φ := Φ) (packedInputType Γ) A B) ≫
          packedBoundArrow p.Eqv hr :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition.pack_let₂ p includeBind ha hr

include includeBind in
theorem generated_pack_let₂ {A B : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hr : HasType (B :: A :: Γ) r L)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)))
    (gr : Generated p.Eqv (packedBoundArrow p.Eqv hr)) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.let₂ ha hr)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition.generated_pack_let₂ p includeBind ha hr ga gr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition
