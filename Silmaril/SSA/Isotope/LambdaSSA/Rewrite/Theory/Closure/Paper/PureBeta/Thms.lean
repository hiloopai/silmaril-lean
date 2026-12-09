module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.PureBeta.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Denotation.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PureBeta

/-! # Soundness of β for certified pure operands

In every coherent model whose pure-annotated instructions are value maps
(`hInstr`), the pure operand denotes a value map (`Tm.Pure.denotes_map`), and
binding it agrees with substituting it into the region body
(`RegionDenotes.substValue`, with `extend` of a value map the Cartesian
pairing). So the seed has one common denotation for both sides
(`seedDenotes`), and the contextual closure with the Paper equations preserves
the denotation (`sound`).
-/

public section

universe v₁ v₂ u₁ u₂ u₃ u₄ u₅

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.PureBeta

open CategoryTheory CategoryTheory.Limits
open Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open scoped MonoidalCategory

variable {V : Type u₁} {C : Type u₂}
  [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  {τ : Type u₃} [TypeFormers τ] (M : TypeModel τ V)
  {Φ : Type u₄} [HasTy Φ τ] [InstructionModel J M Φ] {ε : Type u₅} [HasEff Φ ε] {pe : ε}

/-- **Pure β has a common denotation** in every model whose pure instructions
are value maps. -/
theorem seedDenotes
    (hInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Γ : VCtx τ} {r s : Region Φ} {L : LCtx τ} (h : Step pe Γ r s L)
    (hr : HasType Γ r L) (hs : HasType Γ s L) :
    ∃ f, RegionDenotes J M hr f ∧ RegionDenotes J M hs f :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PureBeta.seedDenotes J M hInstr h hr hs

variable [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M]

/-- **Pure β with the Paper equations preserves the denotation.** -/
theorem sound
    (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)
    (hInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Γ : VCtx τ} {r s : Region Φ} {L : LCtx τ}
    (eq : Eqv pe Γ r s L) (hr : HasType Γ r L) (hs : HasType Γ s L) :
    denoteRegion J M hr = denoteRegion J M hs :=
  eq.sound J M shared (fun h => seedDenotes J M hInstr h) hr hs

end Silmaril.Isotope.LambdaSSA.Region.Paper.PureBeta
