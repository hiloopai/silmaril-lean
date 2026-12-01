module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.CfgEta.Category.Tensor.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition

/-! # Packed unary let, weakening and head returns at arbitrary captures

In every presentation of the least closure, and at every capture `Γ` and
ordered exit list `L`:

* `pack_let`: unary let is the retaining evaluation of its scrutinee, then the
  packed body at the extended record `packedInputType Γ × A`;
* `retain_eq`: retention is the diagonal followed by the untagged packed
  return of the scrutinee on the right factor;
* `pack_weaken`: weakening by a newest capture precomposes the first projection;
* `pack_head`: a region reading only the newest capture is the second
  projection, the region and the exit tag;
* `pack_newestPair`: returning the two newest captures is right whiskering of
  the second projection.

The proofs compare at the original interface. They use once-bound η, input
repacking, exit decoding and product β; the record spine is kept exact.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

open CategoryTheory
open Paper.Extension.Singleton (ofRegion packedBoundArrow productFst productSnd diagonalArrow
  whiskerLeftFunctor ofType)
open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] {pe : ε}
  (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe) {Γ : VCtx τ} {L : LCtx τ}

theorem packedReturn_typed {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    ValueBranches [packedInputType Γ] (packedReturn Γ a) [A] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.packedReturn_typed ha

theorem retainRegion_typed {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    ValueBranches [packedInputType Γ] (retainRegion Γ a) [packedInputType (A :: Γ)] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.retainRegion_typed ha

theorem tag_typed (D : τ) : ValueBranches [D] (.br 0 (.inl (.var 0)) : Region Φ) [packedExitType [D]] :=
  .br (ℓ := 0) rfl (.inl (.var (i := 0) rfl))

/-- Unary let at an arbitrary capture and ordered exit list. -/
theorem pack_let {A : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a A) (hr : HasType (A :: Γ) r L) :
    packedBoundArrow p.Eqv (HasType.let₁ ha hr) = ofRegion p.Eqv (retainRegion_typed ha) ≫ packedBoundArrow p.Eqv hr :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.pack_let p ha hr

theorem retain_eq {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    ofRegion p.Eqv (retainRegion_typed ha) =
      diagonalArrow p.Eqv (ofType p.Eqv (packedInputType Γ)) ≫
        (whiskerLeftFunctor p.Eqv (ofType p.Eqv (packedInputType Γ))).map (ofRegion p.Eqv (packedReturn_typed ha)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.retain_eq p ha

theorem pack_return {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl ha) =
      ofRegion p.Eqv (packedReturn_typed ha) ≫ ofRegion p.Eqv (tag_typed (Φ := Φ) A) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.pack_return p ha

theorem packedReturn_eq {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    ofRegion p.Eqv (packedReturn_typed ha) =
      packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl ha) ≫ untag p A :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.packedReturn_eq p ha

theorem pack_weaken (A : τ) {r : Region Φ} (hr : HasType Γ r L) :
    packedBoundArrow p.Eqv (hr.renameVars (Ren.wk Γ A)) =
      productFst p.Eqv (packedInputType Γ) A ≫ packedBoundArrow p.Eqv hr :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.pack_weaken p A hr

theorem head_typed {Y D : τ} {q : Region Φ} (hq : HasType [Y] q [D]) : HasType (Y :: Γ) q [D] :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.head_typed hq

theorem pack_head {Y D : τ} {q : Region Φ} (hq : ValueBranches [Y] q [D]) :
    packedBoundArrow p.Eqv (head_typed (Γ := Γ) hq.hasType) =
      productSnd p.Eqv (packedInputType Γ) Y ≫ ofRegion p.Eqv hq ≫ ofRegion p.Eqv (tag_typed (Φ := Φ) D) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.pack_head p hq

theorem pack_newestPair (A B : τ) :
    packedBoundArrow p.Eqv (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl
      (.pair (.var (Γ := B :: A :: Γ) (i := 1) rfl) (.var (i := 0) rfl)) : HasType (B :: A :: Γ)
        (.br 0 (.pair (.var 1) (.var 0)) : Region Φ) [Silmaril.product A B]) =
      ofRegion p.Eqv (CfgEta.TypeCategory.whiskerRightRegion_typed B
        (CfgEta.TypeCategory.productSndBranches (Φ := Φ) (packedInputType Γ) A)) ≫
        ofRegion p.Eqv (tag_typed (Φ := Φ) (Silmaril.product A B)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.pack_newestPair p A B

/-- Generation is closed under unary let at arbitrary captures and exits. -/
theorem generated_pack_let {A : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a A) (hr : HasType (A :: Γ) r L)
    (ga : Generated p.Eqv (packedBoundArrow p.Eqv (HasType.br (L := [A]) (ℓ := 0) rfl ha)))
    (gr : Generated p.Eqv (packedBoundArrow p.Eqv hr)) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.let₁ ha hr)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.generated_pack_let p ha hr ga gr

theorem generated_pack_weaken (A : τ) {r : Region Φ} (hr : HasType Γ r L)
    (g : Generated p.Eqv (packedBoundArrow p.Eqv hr)) :
    Generated p.Eqv (packedBoundArrow p.Eqv (hr.renameVars (Ren.wk Γ A))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.generated_pack_weaken p A hr g

theorem generated_pack_head {Y D : τ} {q : Region Φ} (hq : ValueBranches [Y] q [D])
    (g : Generated p.Eqv (ofRegion p.Eqv hq)) :
    Generated p.Eqv (packedBoundArrow p.Eqv (head_typed (Γ := Γ) hq.hasType)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition.generated_pack_head p hq g

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition
