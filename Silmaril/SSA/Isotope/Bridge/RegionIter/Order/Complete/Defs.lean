module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs

/-! # Ordered validity of native region inequalities

`OrderedRegionValidity pe R hr hr'` is ordered validity of a native
λSSA region inequality (full syntax, free type codes) in the locally small
coherent class of `Ordered.OrderedLocallySmallValidity`. That class has
`Type 1` objects and small homs, a central unit, LetIter typing coherence,
shared tensor comparisons and pure primitive interpretations. Each model
carries a chosen hom preorder with `Ordered.Laws` in which the primitive
refinements `R` hold. `R` is a theory on LetIter terms, which is the
compiled syntax.

A model satisfies the inequality when `denoteRegion hr ≤ denoteRegion hr'`.
-/

@[expose] public section

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open SSA.FiniteSum (sumTy)
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote TypingCoherent)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

/-- Ordered validity of a native region inequality in the locally small class. -/
def OrderedRegionValidity {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)
    (R : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α))
    {r r' : LambdaSSA.Region Φ} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)) : Prop :=
  ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C)
    [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel (Ty α) V) [InstructionModel J M Φ] (ord : ∀ X Y : C, Preorder (X ⟶ Y)),
    (letI := ord; LetIter.Semantics.Categorical.Ordered.Laws C) →
    TypingCoherent (ν := Empty) J M Φ →
    (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    (letI := ord
     ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : ITm Empty Φ m} {B : Ty α}, R γ x y B →
      ∀ (dx : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) γ x B) (dy : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) γ y B),
        denote J M dx ≤ denote J M dy) →
    letI := ord
    denoteRegion J M hr ≤ denoteRegion J M hr'

end Silmaril.Isotope.Morphism.SSAIter
