module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Uniformity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Denotation.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure

/-! # Soundness of the typed uniformity rule in a Freyd model -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton.Uniformity

open CategoryTheory CategoryTheory.Limits
open Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open scoped MonoidalCategory

universe u v u₁ u₂ v₁ v₂

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop}
  {State : MorphismProperty (Paper.TypeCategory (τ := τ) Φ)}
  {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel τ V)
  [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

local notation "P" => Paper.TypeCategory (τ := τ) Φ
local notation "F" => Paper.TypeCategory.denoteFunctor (Φ := Φ) J M shared

/-- An instruction-free return lands in the image of the value functor without
a purity assumption on the interpretation of primitive instructions. -/
theorem instructionFree_value {A D : P} {h : A ⟶ D}
    (hh : InstructionFreeReturn h) :
    ∃ p : M.obj (show τ from A) ⟶ M.obj (show τ from D), (F).map h = J.map p :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure.instructionFree_value J M shared hh

/-- The typed rule is sound whenever the seeds share a denotation at their
typed endpoints and each allowed state map denotes the image of a value map. -/
theorem sound (seeds : SeedDenotes (Seed := Seed) J M)
    (value : ∀ {A D : P} {h : A ⟶ D}, State h →
      ∃ p : M.obj (show τ from A) ⟶ M.obj (show τ from D), (F).map h = J.map p)
    {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ} (h : Least Seed State Γ r s L)
    (hr : HasType Γ r L) (hs : HasType Γ s L) :
    denoteRegion J M hr = denoteRegion J M hs :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure.sound J M shared seeds value h hr hs

end Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton.Uniformity
