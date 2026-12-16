module

public import Silmaril.SSA.IndexedLambdaSSA.Expansion.Thms

/-! # Exact typing with heterogeneous fields and alternatives -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w

variable {p : Profile} {Φ : Type u} {ν : Type v} {τ : Type w} [TypeFormers τ] [HasTy Φ τ]

/-- Each field and each alternative has its own type. -/
inductive Expr.Typed : List τ → Expr p Φ → τ → Prop
  | var {Γ i A} : Γ[i]? = some A → Typed Γ (.var i) A
  | op {Γ f a} : Typed Γ a (instrSrc f) → Typed Γ (.op f a) (instrTrg f)
  | let₁ {Γ a b A B} : Typed Γ a A → Typed (A :: Γ) b B → Typed Γ (.let₁ a b) B
  | tuple {Γ k a} {f : Spelling p k} (A : Fin k → τ) :
      (∀ i, Typed Γ (a i) (A i)) → Typed Γ (.tuple f a) (prodTy A)
  | get {Γ k i a} {f : Spelling p k} (A : Fin k → τ) :
      Typed Γ a (prodTy A) → Typed Γ (.get f i a) (A i)
  | split {Γ f a b A B C} : Typed Γ a (product A B) →
      Typed (B :: A :: Γ) b C → Typed Γ (.split f a b) C
  | inj {Γ k i a} {f : Spelling p k} (A : Fin k → τ) :
      Typed Γ a (A i) → Typed Γ (.inj f i a) (sumTy A)
  | matchSum {Γ k a b B} {f : Spelling p k} (A : Fin k → τ) :
      Typed Γ a (sumTy A) → (∀ i, Typed (A i :: Γ) (b i) B) → Typed Γ (.matchSum f a b) B

/-- All arms of a region share the same exits. A CFG extends that list locally. -/
inductive Region.Typed : List τ → Region p Φ → List τ → Prop
  | br {Γ L l a A} : L[l]? = some A → Expr.Typed Γ a A → Typed Γ (.br l a) L
  | let₁ {Γ L a b A} : Expr.Typed Γ a A → Typed (A :: Γ) b L → Typed Γ (.let₁ a b) L
  | split {Γ L f a b A B} : Expr.Typed Γ a (product A B) →
      Typed (B :: A :: Γ) b L → Typed Γ (.split f a b) L
  | matchSum {Γ L k a b} {f : Spelling p k} (A : Fin k → τ) :
      Expr.Typed Γ a (sumTy A) → (∀ i, Typed (A i :: Γ) (b i) L) → Typed Γ (.matchSum f a b) L
  | cfg {Γ L e k b} (R : Fin k → τ) : Typed Γ e (List.ofFn R ++ L) →
      (∀ i, Typed (R i :: Γ) (b i) (List.ofFn R ++ L)) → Typed Γ (.cfg e k b) L

/-- The ambient free context stays fixed while local binders extend the bound context. -/
inductive Iter.Typed [DecidableEq ν] (Γ : Ctx ν τ) :
    {n : Nat} → BoundCtx τ n → Iter p ν Φ n → τ → Prop
  | fv {n x A} {β : BoundCtx τ n} : Γ.lookup x = some A → Typed Γ β (.fv x) A
  | bv {n i} {β : BoundCtx τ n} : Typed Γ β (.bv i) (β.get i)
  | op {n f a} {β : BoundCtx τ n} : Typed Γ β a (instrSrc f) → Typed Γ β (.op f a) (instrTrg f)
  | let₁ {n a b A B} {β : BoundCtx τ n} :
      Typed Γ β a A → Typed Γ (β.snoc A) b B → Typed Γ β (.let₁ a b) B
  | tuple {n k a} {β : BoundCtx τ n} {f : Spelling p k} (A : Fin k → τ) :
      (∀ i, Typed Γ β (a i) (A i)) → Typed Γ β (.tuple f a) (prodTy A)
  | get {n k i a} {β : BoundCtx τ n} {f : Spelling p k} (A : Fin k → τ) :
      Typed Γ β a (prodTy A) → Typed Γ β (.get f i a) (A i)
  | split {n f a b A B C} {β : BoundCtx τ n} : Typed Γ β a (product A B) →
      Typed Γ ((β.snoc A).snoc B) b C → Typed Γ β (.split f a b) C
  | inj {n k i a} {β : BoundCtx τ n} {f : Spelling p k} (A : Fin k → τ) :
      Typed Γ β a (A i) → Typed Γ β (.inj f i a) (sumTy A)
  | matchSum {n k a b B} {β : BoundCtx τ n} {f : Spelling p k} (A : Fin k → τ) :
      Typed Γ β a (sumTy A) → (∀ i, Typed Γ (β.snoc (A i)) (b i) B) → Typed Γ β (.matchSum f a b) B
  | iter {n a b A B} {β : BoundCtx τ n} : Typed Γ β a A →
      Typed Γ (β.snoc A) b (coprod B A) → Typed Γ β (.iter a b) B

end Silmaril.SSA.IndexedLambdaSSA
