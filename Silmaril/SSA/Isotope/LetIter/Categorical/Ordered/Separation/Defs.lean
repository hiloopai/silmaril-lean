module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Defs

/-! # Ordered validity in the locally small class

`OrderedLocallySmallValidity pe R da db`: in every model of the existing
locally small coherent shared-tensor class (`RepairedLocallySmallValidity`:
`Type 1` objects, small homs, central unit, typing coherence, shared tensor
comparisons, pure primitive interpretations), equipped with any chosen hom
preorder satisfying `Ordered.Laws` in which the primitive refinements `R`
hold, the two derivations are ordered.

The order is chosen per model together with the model, so models with the
discrete order are included. For the empty primitive theory (`emptyTheory`)
ordered validity is therefore no stronger than equational validity.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

/-- The discrete hom preorder: equality. -/
@[instance_reducible] def discreteOrder (C : Type 1) [Category.{0} C] : ∀ X Y : C, Preorder (X ⟶ Y) :=
  fun _ _ => { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ h k => h.trans k }

/-- The empty primitive refinement theory. -/
def emptyTheory : TypedRelation Empty Φ τ := fun _ _ _ _ => False

/-- Ordered validity in the locally small class, for primitive refinements `R`. -/
def OrderedLocallySmallValidity (pe : ε) (R : TypedRelation Empty Φ τ) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ (Ctx.nil : Ctx Empty τ) β a A) (db : Derivation Φ (Ctx.nil : Ctx Empty τ) β b A) :
    Prop :=
  ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C)
    [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel τ V) [InstructionModel J M Φ] (ord : ∀ X Y : C, Preorder (X ⟶ Y)),
    (letI := ord; Laws C) →
    TypingCoherent (ν := Empty) J M Φ →
    (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    (letI := ord
     ∀ {m : Nat} {γ : BoundCtx τ m} {x y : Tm Empty Φ m} {B : τ}, R γ x y B →
      ∀ (dx : Derivation Φ (Ctx.nil : Ctx Empty τ) γ x B) (dy : Derivation Φ (Ctx.nil : Ctx Empty τ) γ y B),
        denote J M dx ≤ denote J M dy) →
    letI := ord
    denote J M da ≤ denote J M db

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered
