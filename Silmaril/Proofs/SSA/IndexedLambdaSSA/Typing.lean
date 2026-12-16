module

public import Silmaril.SSA.IndexedLambdaSSA.Typing.Defs
import Silmaril.SSA.Isotope.LetIter.AbortSequence.Defs

/-! # Typing of the compact binary macros and quotation -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedProducts
open Silmaril.Isotope

universe u v w

variable {p : Profile} {Φ : Type u} {ν : Type v} {τ : Type w} [TypeFormers τ] [HasTy Φ τ]

variable {k : Nat}

private theorem tuple_typed {X : Type*} (R : X → τ → Prop) {e : X} {pair : X → X → X}
    (he : R e unit) (hp : ∀ {a b A B}, R a A → R b B → R (pair a b) (product A B))
    {a : Fin k → X} (A : Fin k → τ) (h : ∀ i, R (a i) (A i)) :
    R (fold e pair a) (prodTy A) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    cases k with
    | zero => exact h 0
    | succ k => exact hp (h 0) (ih _ (fun i => h i.succ))

private theorem tag_typed {X : Type*} (R : X → τ → Prop) {l r : X → X}
    (hl : ∀ {a A B}, R a A → R (l a) (coprod A B))
    (hr : ∀ {a A B}, R a B → R (r a) (coprod A B))
    {a : X} (A : Fin k → τ) (i : Fin k) (h : R a (A i)) : R (tag l r i a) (sumTy A) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rw [Fin.eq_zero i] at h; exact h
    | succ k =>
      revert h
      refine Fin.cases (fun h => hl h) (fun j h => ?_) i
      exact hr (ih (fun i => A i.succ) j h)

private theorem field_typed {X : Type*} (R : X → τ → Prop) {l r : X → X}
    (hl : ∀ {a A B}, R a (product A B) → R (l a) A)
    (hr : ∀ {a A B}, R a (product A B) → R (r a) B)
    {a : X} (A : Fin k → τ) (i : Fin k) (h : R a (prodTy A)) : R (field l r i a) (A i) := by
  induction k generalizing a with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rw [Fin.eq_zero i]; exact h
    | succ k =>
      refine Fin.cases (hl h) (fun j => ?_) i
      exact ih (fun i => A i.succ) j (hr h)

private def two {X : Type*} (a b : X) : Fin 2 → X := Fin.cases a (fun _ => b)

private theorem both {P : Fin 2 → Prop} (a : P 0) (b : P 1) : ∀ i, P i :=
  Fin.cases a (fun i => by rw [Fin.eq_zero i]; exact b)

section Expr
variable {Γ : List τ} {B : τ}

private theorem dispatchExpr (A : Fin k → τ) {a : LambdaSSA.Tm Φ}
    {b : Fin k → LambdaSSA.Tm Φ}
    (ha : LambdaSSA.Tm.HasType Γ a (sumTy A))
    (hb : ∀ i, LambdaSSA.Tm.HasType (A i :: Γ) (b i) B) :
    LambdaSSA.Tm.HasType Γ (Expr.dispatch a b) B := by
  induction k generalizing Γ a with
  | zero => exact .abort ha
  | succ k ih =>
    match k with
    | 0 => exact .let₁ ha (hb 0)
    | 1 => exact .case ha (hb 0) (hb 1)
    | _ + 2 =>
      refine .case ha (hb 0) (ih (fun i => A i.succ) (.var rfl) ?_)
      exact fun j => (hb j.succ).rename ((Isotope.SSA.Ren.wk Γ _).lift _)

theorem expandExpr {t : Expr p Φ} (h : Expr.Typed Γ t B) :
    LambdaSSA.Tm.HasType Γ t.expand B := by
  induction h with
  | var h => exact .var h
  | op _ ha => exact .op ha
  | let₁ _ _ ha hb => exact .let₁ ha hb
  | split _ _ ha hb => exact .let₂ ha hb
  | tuple A _ ih => exact tuple_typed _ .unit (fun h h' => .pair h h') A ih
  | inj A _ ih => exact tag_typed _ (fun h => .inl h) (fun h => .inr h) A _ ih
  | get A _ ih =>
    exact field_typed _ (fun h => .let₂ h (.var rfl)) (fun h => .let₂ h (.var rfl)) A _ ih
  | matchSum A _ _ ha hb => exact dispatchExpr A ha hb

theorem quoteExpr (p : Profile) {t : LambdaSSA.Tm Φ} (h : LambdaSSA.Tm.HasType Γ t B) :
    Expr.Typed Γ (Expr.quote p t) B := by
  induction h with
  | var h => exact .var h
  | op _ ha => exact .op ha
  | let₁ _ _ ha hb => exact .let₁ ha hb
  | let₂ _ _ ha hb => exact .split ha hb
  | unit => exact .tuple Fin.elim0 (fun i => i.elim0)
  | @pair _ _ _ X Y _ _ ha hb => exact .tuple (two X Y) (both ha hb)
  | @inl _ _ X Y _ ha => exact .inj (two X Y) ha
  | @inr _ _ X Y _ ha => exact .inj (two X Y) ha
  | abort _ ha => exact .matchSum Fin.elim0 ha (fun i => i.elim0)
  | @case _ _ _ _ X Y _ _ _ _ he hl hr => exact .matchSum (two X Y) he (both hl hr)

end Expr

section Region
variable {Γ : List τ} {L : List τ}

private theorem dispatchRegion (A : Fin k → τ) {a : LambdaSSA.Tm Φ}
    {b : Fin k → LambdaSSA.Region Φ}
    (ha : LambdaSSA.Tm.HasType Γ a (sumTy A))
    (hb : ∀ i, LambdaSSA.Region.HasType (A i :: Γ) (b i) L) :
    LambdaSSA.Region.HasType Γ (Region.dispatch a b) L := by
  induction k generalizing Γ a with
  | zero => exact .cfg (fun _ => unit) (.br rfl (.abort ha)) (fun _ => .br rfl .unit)
  | succ k ih =>
    match k with
    | 0 => exact .let₁ ha (hb 0)
    | 1 => exact .case ha (hb 0) (hb 1)
    | _ + 2 =>
      refine .case ha (hb 0) (ih (fun i => A i.succ) (.var rfl) ?_)
      exact fun j => (hb j.succ).renameVars ((Isotope.SSA.Ren.wk Γ _).lift _)

theorem expandRegion {t : Region p Φ} (h : Region.Typed Γ t L) :
    LambdaSSA.Region.HasType Γ t.expand L := by
  induction h with
  | br h a => exact .br h (expandExpr a)
  | let₁ h _ ih => exact .let₁ (expandExpr h) ih
  | split h _ ih => exact .let₂ (expandExpr h) ih
  | matchSum A h _ ih => exact dispatchRegion A (expandExpr h) ih
  | cfg R _ _ he hb => exact .cfg R he hb

theorem quoteRegion (p : Profile) {t : LambdaSSA.Region Φ} (h : LambdaSSA.Region.HasType Γ t L) :
    Region.Typed Γ (Region.quote p t) L := by
  induction h with
  | br h a => exact .br h (quoteExpr p a)
  | let₁ h _ ih => exact .let₁ (quoteExpr p h) ih
  | let₂ h _ ih => exact .split (quoteExpr p h) ih
  | @case _ _ _ _ _ X Y h _ _ hl hr =>
    exact .matchSum (two X Y) (quoteExpr p h) (both hl hr)
  | cfg R _ _ he hb => exact .cfg R he hb

end Region

section Iter
open LetIter.LocallyNameless (Tm HasType)

variable [DecidableEq ν] {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {B : τ}

private theorem dispatchIter (A : Fin k → τ) {a : Tm ν Φ n}
    {b : Fin k → Tm ν Φ (n + 1)}
    (ha : HasType Φ Γ β a (sumTy A))
    (hb : ∀ i, HasType Φ Γ (β.snoc (A i)) (b i) B) :
    HasType Φ Γ β (Iter.dispatch a b) B := by
  induction k generalizing n with
  | zero => exact .abort ha
  | succ k ih =>
    match k with
    | 0 => exact .let₁ ha (hb 0)
    | 1 => exact .case ha (hb 0) (hb 1)
    | _ + 2 =>
      refine .case ha (hb 0) (ih (fun i => A i.succ) .bv ?_)
      exact fun j => (hb j.succ).underBinder

theorem expandIter {t : Iter p ν Φ n} (h : Iter.Typed Γ β t B) :
    HasType Φ Γ β t.expand B := by
  induction h with
  | fv h => exact .fv h
  | bv => exact .bv
  | iter _ _ ha hb => exact .iter ha hb
  | op _ ha => exact .op ha
  | let₁ _ _ ha hb => exact .let₁ ha hb
  | split _ _ ha hb => exact .let₂ ha hb
  | tuple A _ ih => exact tuple_typed _ .unit (fun h h' => .pair h h') A ih
  | inj A _ ih => exact tag_typed _ (fun h => .inl h) (fun h => .inr h) A _ ih
  | get A _ ih =>
    exact field_typed _ (fun h => .let₂ h .bv) (fun h => .let₂ h .bv) A _ ih
  | matchSum A _ _ ha hb => exact dispatchIter A ha hb

theorem quoteIter (p : Profile) {t : Tm ν Φ n} (h : HasType Φ Γ β t B) :
    Iter.Typed Γ β (Iter.quote p t) B := by
  induction h with
  | fv h => exact .fv h
  | bv => exact .bv
  | iter _ _ ha hb => exact .iter ha hb
  | op _ ha => exact .op ha
  | let₁ _ _ ha hb => exact .let₁ ha hb
  | let₂ _ _ ha hb => exact .split ha hb
  | unit => exact .tuple Fin.elim0 (fun i => i.elim0)
  | @pair _ _ _ _ X Y _ _ ha hb => exact .tuple (two X Y) (both ha hb)
  | @inl _ _ _ X Y _ ha => exact .inj (two X Y) ha
  | @inr _ _ _ X Y _ ha => exact .inj (two X Y) ha
  | abort _ ha => exact .matchSum Fin.elim0 ha (fun i => i.elim0)
  | @case _ _ _ _ _ X Y _ _ _ _ he hl hr => exact .matchSum (two X Y) he (both hl hr)

end Iter

end Silmaril.Proofs.SSA.IndexedLambdaSSA
