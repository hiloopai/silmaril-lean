module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Preorder.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Separation.Defs

/-! # Open ordered strong Elgot validity, and the open preorder theory

- `openPreTheory`: for a preordered primitive signature `PSig K P src trg`, the
  direct open axioms `op ⟨k, p⟩ t ⊑ op ⟨k, q⟩ t` whenever `p ≤ q`. Here `t` is
  any term over the free names, in any bound context.
- `OpenElgotValid pe Γ R' da db`: in every model of the locally small ordered
  strong Elgot class of `OrderedLocallySmallValidity` that satisfies the open
  theory `R'` over `Γ`, the embedded derivations are ordered. The class is:
  - `Type 1` objects and small homs;
  - a strong Elgot Freyd category with a central unit;
  - a hom preorder satisfying the LetIter `Laws`;
  - shared tensor comparisons and pure primitives as value maps;
  - typing coherence for closed syntax.
  This is exactly the model class of `OrderedLocallySmallValidity`. Typing
  coherence at the open name universe is not assumed: for LetCase terms it
  follows from closed coherence by packing (`OpenPreorderProofs.coherent_open`).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Tm TypedRelation)
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open Ordered.Preorder (PSig)

/-- The direct open axioms of a preorder on primitives. -/
def openPreTheory {K : Type} {P : K → Type} {α : Type} {src trg : K → Ty α} [∀ k, Preorder (P k)]
    {ν : Type} : TypedRelation ν (PSig K P src trg) (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm ν (PSig K P src trg) n), p ≤ q ∧
    a = .op ⟨k, p⟩ t ∧ b = .op ⟨k, q⟩ t

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

/-- Open ordered strong Elgot validity, for an open primitive theory `R'` over `Γ`. -/
def OpenElgotValid (pe : ε) {ν : Type} [DecidableEq ν] (Γ : Ctx ν τ) (R' : TypedRelation ν Φ τ)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ}
    (da : Derivation Φ Γ β a A) (db : Derivation Φ Γ β b A) : Prop :=
  ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C)
    [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel τ V) [InstructionModel J M Φ] (ord : ∀ X Y : C, Preorder (X ⟶ Y)),
    (letI := ord; LetIter.Semantics.Categorical.Ordered.Laws C) →
    LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ →
    (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    (letI := ord
     ∀ {m : Nat} {γ : BoundCtx τ m} {x y : Tm ν Φ m} {B : τ}, R' γ x y B →
      ∀ (dx : Derivation Φ Γ γ x B) (dy : Derivation Φ Γ γ y B),
        LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation dx) ≤
          LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation dy)) →
    letI := ord
    LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation da) ≤
      LetIter.Semantics.Categorical.denote J M (Morphism.CaseIter.derivation db)

end Silmaril.Isotope.LetCase.Syntactic
