module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Sum.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.RetainedCase.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition

/-! # Packed case dispatch at arbitrary captures and ordered exits

In every presentation of the least closure, case on the newest sum capture
is the chosen distributor of the original capture record over the sum,
`P × (A + B) → P × A + P × B`, followed by the exact copair of the two
packed arms at their extended records `P × A` and `P × B`. The distributor
is used in its forward direction; generation obtains it as the inverse of
the codistributor copair. Branching to any exit of any ordered exit list
evaluates its argument once, then tags it.

If the presentation contains the Fig. 19 case-to-bind conversion
`Paper.WithCaseBind.Step`, a case on a computed scrutinee is the scrutinee
retained exactly once, then the distributor, then the copair of the packed
arms. Generation is closed under that former.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

open CategoryTheory
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.ValueCoproducts (exactCopair)
open Paper.Extension.Singleton.Generation (Generated)
open Paper.RetainedCase (boundCase boundCase_hasType)
open CfgEta.TypeCategory.Retained (distributorRegion_typed)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] {pe : ε}
  (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe) {Γ : VCtx τ} {L : LCtx τ}

theorem pack_caseHead {A B : τ} {l r : Region Φ} (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L) :
    packedBoundArrow p.Eqv (boundCase_hasType hl hr) =
      ofRegion p.Eqv (distributorRegion_typed (Φ := Φ) (packedInputType Γ) A B) ≫
        exactCopair p.Eqv (packedBoundArrow p.Eqv hl) (packedBoundArrow p.Eqv hr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition.pack_caseHead p hl hr

theorem generated_caseHead {A B : τ} {l r : Region Φ} (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L)
    (gl : Generated p.Eqv (packedBoundArrow p.Eqv hl)) (gr : Generated p.Eqv (packedBoundArrow p.Eqv hr)) :
    Generated p.Eqv (packedBoundArrow p.Eqv (boundCase_hasType hl hr)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition.generated_caseHead p hl hr gl gr

theorem generated_pack_br {ℓ : Nat} {D : τ} {a : Tm Φ} (hi : At L ℓ D) (ha : Tm.HasType Γ a D)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [D]) (ℓ := 0) rfl ha))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br hi ha)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition.generated_pack_br p hi ha ga

variable (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
  Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)

include includeCaseBind in
theorem pack_case {A B : τ} {a : Tm Φ} {l r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.coprod A B))
    (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L) :
    packedBoundArrow p.Eqv (HasType.case ha hl hr) =
      ofRegion p.Eqv (retainRegion_typed ha) ≫
        ofRegion p.Eqv (distributorRegion_typed (Φ := Φ) (packedInputType Γ) A B) ≫
          exactCopair p.Eqv (packedBoundArrow p.Eqv hl) (packedBoundArrow p.Eqv hr) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition.pack_case p includeCaseBind ha hl hr

include includeCaseBind in
theorem generated_pack_case {A B : τ} {a : Tm Φ} {l r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.coprod A B))
    (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl ha)))
    (gl : Generated p.Eqv (packedBoundArrow p.Eqv hl)) (gr : Generated p.Eqv (packedBoundArrow p.Eqv hr)) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.case ha hl hr)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition.generated_pack_case p includeCaseBind ha hl hr ga gl gr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition
