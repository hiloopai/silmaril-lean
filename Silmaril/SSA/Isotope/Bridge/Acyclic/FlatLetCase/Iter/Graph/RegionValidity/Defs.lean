module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Defs

/-! # Validity restricted to region-coherent repaired models

`RepairedLocallySmallValidity` quantifies over every repaired-class model:
coherent shared-tensor, central-unit strong Elgot Freyd models with pure
primitive interpretations. The two predicates below quantify over the same
models that are also `RegionTypingCoherent`, the class in which the chosen
`denoteRegion` is the unique structural region arrow.

- `RepairedRegionValidity pe h h'`: the original λSSA regions have equal
  `denoteRegion` in that class.
- `RepairedCoherentValidity pe da db`: two LetIter derivations have equal
  `denote` in that class.

Over free type codes `Ty α` every model is `RegionTypingCoherent`
(`RegionTypingCoherent.freeCodes`), so the restriction is vacuous there. Over
non-free type codes some models are not `RegionTypingCoherent`
(`Cardinal.not_regionTypingCoherent`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent denote)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

/-- Equal chosen region denotations in every repaired-class model that is
also `RegionTypingCoherent`. -/
def RepairedRegionValidity {Γ : VCtx τ} {r r' : Region Φ} {L : LCtx τ}
    (h : Region.HasType Γ r L) (h' : Region.HasType Γ r' L) : Prop :=
  ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C)
    [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M],
    TypingCoherent (ν := Empty) J M Φ →
    (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    denoteRegion J M h = denoteRegion J M h'

/-- `RepairedLocallySmallValidity` restricted to `RegionTypingCoherent` models. -/
def RepairedCoherentValidity {n : Nat} {β : BoundCtx τ n} {a b : ITm Empty Φ n} {A : τ}
    (da : IDer Φ (Ctx.nil : Ctx Empty τ) β a A)
    (db : IDer Φ (Ctx.nil : Ctx Empty τ) β b A) : Prop :=
  ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C)
    [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M],
    TypingCoherent (ν := Empty) J M Φ →
    (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    denote J M da = denote J M db

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
