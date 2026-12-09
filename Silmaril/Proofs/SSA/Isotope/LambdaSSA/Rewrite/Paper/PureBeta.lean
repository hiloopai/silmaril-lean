module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.PureBeta.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Purity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Soundness.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Proofs: β for certified pure operands -/

public section

universe v₁ v₂ u₁ u₂ u₃ u₄ u₅

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PureBeta

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open Region.Paper.PureBeta (Step)

variable {V : Type u₁} {C : Type u₂}
  [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  {τ : Type u₃} [TypeFormers τ] (M : TypeModel τ V)
  {Φ : Type u₄} [HasTy Φ τ] [InstructionModel J M Φ] {ε : Type u₅} [HasEff Φ ε] {pe : ε}

/-- A pure operand denotes a value map, so binding it and substituting it
have one common denotation (`RegionDenotes.substValue`). -/
theorem seedDenotes
    (hInstr : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p)
    {Γ : VCtx τ} {r s : Region Φ} {L : LCtx τ} (h : Step pe Γ r s L)
    (hr : Region.HasType Γ r L) (hs : Region.HasType Γ s L) :
    ∃ f, RegionDenotes J M hr f ∧ RegionDenotes J M hs f := by
  cases h with
  | beta hp ha hb =>
    obtain ⟨p, da⟩ := Tm.Pure.denotes_map J M hp ha hInstr
    obtain ⟨f, dr⟩ := regionDenotes_exists J M hb
    obtain ⟨_, dt⟩ := RegionDenotes.substValue J M dr da
    have dlet := RegionDenotes.let₁ da dr
    simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind,
      Silmaril.Isotope.LetIter.Semantics.Categorical.extend_map] at dlet
    exact ⟨_, dlet, dt⟩

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PureBeta
