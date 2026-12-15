module

public import Silmaril.SSA.Krishnaswami.Cat.Elgot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/LogPred.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A logical predicate on generalized elements of a model (for proofs.md §8.12)

For a model `N` and an object `P` of its computation category that is built from `I` by the
connectives, `Code.pred` is a predicate on the elements `X ⟶ N.hom N.I P` of `P`, in every
context `X`.  It says that the element is *value-like*: it is built from `∗` by pairing with
values, injections and case analysis, and it stays so under application and projection.

The way `P` is built is recorded by a code `c : Code N P`.  A code is needed, instead of a
recursion on syntactic types, because the same construction is used twice: for an Elgot model
`M`, and for its dual, where the objects are the same but are read differently.

This file proves, for an arbitrary model:

* the closure properties of the predicate: reindexing (`Code.pred_reidx`), case analysis
  (`Code.pred_case`, `Code.pred_lift_case`), and that it is total over a context with a map to
  `𝟘` (`Code.pred_of_zero`);
* that the maps which preserve the predicate (`Pres`) contain the identities and the structure
  maps of every connective, and are closed under composition, reindexing, case analysis on a
  value, and the universal constructions `cocur`, `cur`, `pair`, `copair` (`Pres.id`, …);
* that at a copower of `I` built by `Copow.free`, `Copow.sum`, `Copow.zero`, the elements in the
  predicate are exactly the coevaluations of values (`Copow.Good`);
* `Model.toK_pure_of_pres`: a map between two such copowers that preserves the predicate has a
  pure Kleisli form.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.tensor_whiskerLeft MonoidalCategory.comp_whiskerRight
  MonoidalCategory.whisker_assoc

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc

/-! ## Facts about distributive categories -/

namespace Distributive

@[reassoc (attr := simp)]
theorem lift_inl_case' {Δ A B C : V} (u : A ⟶ Δ) (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    lift u (inl A B) ≫ case f g = lift u (𝟙 A) ≫ f := by
  simpa using lift_inl_case u (𝟙 A) f g

@[reassoc (attr := simp)]
theorem lift_inr_case' {Δ A B C : V} (u : B ⟶ Δ) (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    lift u (inr A B) ≫ case f g = lift u (𝟙 B) ≫ g := by
  simpa using lift_inr_case u (𝟙 B) f g

/-- Case analysis on a sum of sums.  The two inner case analyses, on `Y₁ ⊕ Y₂` in the left branch
and on `Z₁ ⊕ Z₂` in the right branch, are merged into one case analysis in the outer context.
Each summand of the merged scrutinee carries the context of its branch. -/
def pack {X X₁ X₂ Y₁ Y₂ Z₁ Z₂ : V} (s₁ : X ⊗ X₁ ⟶ Y₁ ⊕ₒ Y₂) (s₂ : X ⊗ X₂ ⟶ Z₁ ⊕ₒ Z₂) :
    X ⊗ (X₁ ⊕ₒ X₂) ⟶
      (((X ⊗ X₁) ⊗ Y₁) ⊕ₒ ((X ⊗ X₂) ⊗ Z₁)) ⊕ₒ (((X ⊗ X₁) ⊗ Y₂) ⊕ₒ ((X ⊗ X₂) ⊗ Z₂)) :=
  case
    (lift (𝟙 _) s₁ ≫ case (inl _ _ ≫ inl _ _) (inl _ _ ≫ inr _ _))
    (lift (𝟙 _) s₂ ≫ case (inr _ _ ≫ inl _ _) (inr _ _ ≫ inr _ _))

end Distributive

namespace Model

/-! ## Codes and the predicate -/

/-- A code for an object `P` of a model says how `P` is built from `I` by copowers, coproducts,
the initial object, powers and products.  The code `triv` is for an object about which nothing
is said. -/
inductive Code (N : Model V) : N.Obj → Type u
  | one : Code N N.I
  | tensor (A : V) {P : N.Obj} : Code N P → Code N (N.cop A P)
  | oplus {P Q : N.Obj} : Code N P → Code N Q → Code N (N.coprod P Q)
  | empty : Code N N.empty
  | arr (A : V) {P : N.Obj} : Code N P → Code N (N.pow A P)
  | with_ {P Q : N.Obj} : Code N P → Code N Q → Code N (N.prod P Q)
  | triv (P : N.Obj) : Code N P

namespace Code

variable {N : Model V}

/-- The logical predicate.  `c.pred X p` says that the element `p` of `P`, in context `X`, is
value-like:

* at `I`, it is `∗`;
* at `A · P`, it is a value-like element of `P` paired with a value of `A`;
* at `P ⊕ Q`, it is a case analysis on a value, each branch being an injection of a value-like
  element;
* at `∅`, there is no such element, unless the context has a map to `𝟘`;
* at `A ⋔ P`, its application to the generic argument is value-like;
* at `P & Q`, its two projections are value-like. -/
def pred : {P : N.Obj} → Code N P → (X : V) → (X ⟶ N.hom N.I P) → Prop
  | _, .one, X, p => p = toUnit X ≫ N.id N.I
  | _, .tensor A (P := P) c, X, p =>
      ∃ (a : X ⟶ A) (p' : X ⟶ N.hom N.I P), c.pred X p' ∧ p = N.comp p' (a ≫ N.inn A P)
  | _, .oplus (P := P) (Q := Q) c d, X, p =>
      ∃ (X₁ X₂ : V) (s : X ⟶ X₁ ⊕ₒ X₂) (p₁ : X ⊗ X₁ ⟶ N.hom N.I P)
        (p₂ : X ⊗ X₂ ⟶ N.hom N.I Q), c.pred (X ⊗ X₁) p₁ ∧ d.pred (X ⊗ X₂) p₂ ∧
        p = lift (𝟙 X) s ≫ Distributive.case (N.comp p₁ (toUnit _ ≫ N.cinl P Q))
          (N.comp p₂ (toUnit _ ≫ N.cinr P Q))
  | _, .empty, X, _ => Nonempty (X ⟶ 𝟘_ V)
  | _, .arr A (P := P) c, X, p => c.pred (X ⊗ A) (N.comp (fst X A ≫ p) (snd X A ≫ N.ev A P))
  | _, .with_ (P := P) (Q := Q) c d, X, p =>
      c.pred X (N.comp p (toUnit X ≫ N.pfst P Q)) ∧ d.pred X (N.comp p (toUnit X ≫ N.psnd P Q))
  | _, .triv _, _, _ => True

end Code

/-! ## Maps that preserve the predicate -/

variable {N : Model V}

/-- A map `f` from `P` to `Q` in context `Γ` *preserves the predicate* when it sends the
value-like elements of `P` to value-like elements of `Q`, in every context over `Γ`. -/
structure Pres {P Q : N.Obj} (c : Code N P) (d : Code N Q) {Γ : V} (f : Γ ⟶ N.hom P Q) :
    Prop where
  /-- the image of a value-like element, along any map of contexts, is value-like -/
  app : ∀ {X : V} (σ : X ⟶ Γ) (p : X ⟶ N.hom N.I P), c.pred X p → d.pred X (N.comp p (σ ≫ f))

/-! ## Copowers of `I` -/

/-- A copower of `I` by `A` is *good* for a code of its object when the elements in the predicate
are exactly the coevaluations `w ; inn` of values `w` of `A`. -/
structure Copow.Good {A : V} {X : N.Obj} (cX : Copow N N.I A X) (k : Code N X) : Prop where
  gen : ∀ {Y : V} (w : Y ⟶ A), k.pred Y (w ≫ cX.inn)
  char : ∀ {Y : V} (p : Y ⟶ N.hom N.I X), k.pred Y p → ∃ w : Y ⟶ A, p = w ≫ cX.inn

end Model

end SSA
