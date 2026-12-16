module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Defs

/-! # Comparing the two folds, including the temporary binders of a switch -/

@[expose] public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Nested Silmaril.Isotope
open LambdaSSA.Semantics (Env extend extend_rename)
open Silmaril.SSA.IndexedProducts (fold fold_map)

universe u v w
variable {Φ : Type u} {α : Type v} {M : Type v → Type w} {p : Profile} {k : Nat}
  (o : Operations Φ α M)

def term (env : Env α) : LambdaSSA.Tm Φ → M (Value α)
  | .var i => o.ret (env i)
  | .unit => o.ret .unit
  | .op f a => o.thenDo (term env a) (o.call f)
  | .pair a b => o.pair (term env a) (term env b)
  | .let₁ a b => o.thenDo (term env a) fun x => term (extend env x) b
  | .let₂ a b => o.thenDo (term env a) (o.unpack fun x y => term (extend (extend env x) y) b)
  | .inl a => o.thenDo (term env a) fun x => o.ret (.inl x)
  | .inr a => o.thenDo (term env a) fun x => o.ret (.inr x)
  | .case a l r => o.thenDo (term env a)
      (o.branch (fun x => term (extend env x) l) (fun x => term (extend env x) r))
  | .abort a => o.thenDo (term env a) fun _ => o.stuck

def code (env : Env α) : LambdaSSA.Region Φ → M (Jump α)
  | .br i a => o.thenDo (term o env a) fun x => o.ret (i, x)
  | .let₁ a b => o.thenDo (term o env a) fun x => code (extend env x) b
  | .let₂ a b => o.thenDo (term o env a) (o.unpack fun x y => code (extend (extend env x) y) b)
  | .case a l r => o.thenDo (term o env a)
      (o.branch (fun x => code (extend env x) l) (fun x => code (extend env x) r))
  | .cfg e _ rows => o.graph (code env e) fun i x => code (extend env x) (rows i)

variable {env env' : Env α} {ρ : Nat → Nat}

private theorem term_rename (a : LambdaSSA.Tm Φ) (h : ∀ i, env' (ρ i) = env i) :
    term o env' (a.rename ρ) = term o env a := by
  induction a generalizing env env' ρ with
  | var i => simp only [LambdaSSA.Tm.rename, term, h]
  | unit => rfl
  | op _ _ ih | inl _ ih | inr _ ih | abort _ ih => simp only [LambdaSSA.Tm.rename, term, ih h]
  | pair _ _ l r => simp only [LambdaSSA.Tm.rename, term, l h, r h]
  | let₁ _ _ l r => simp only [LambdaSSA.Tm.rename, term, l h, r (extend_rename h _)]
  | let₂ _ _ l r =>
    simp only [LambdaSSA.Tm.rename, term, l h, DeBruijn.liftN, r (extend_rename (extend_rename h _) _)]
  | case _ _ _ a l r =>
    simp only [LambdaSSA.Tm.rename, term, a h, l (extend_rename h _), r (extend_rename h _)]

private theorem code_rename (a : LambdaSSA.Region Φ) (h : ∀ i, env' (ρ i) = env i) :
    code o env' (a.renameVars ρ) = code o env a := by
  induction a generalizing env env' ρ with
  | br => simp only [LambdaSSA.Region.renameVars, code, term_rename o _ h]
  | let₁ _ _ ih => simp only [LambdaSSA.Region.renameVars, code, term_rename o _ h, ih (extend_rename h _)]
  | let₂ _ _ ih =>
    simp only [LambdaSSA.Region.renameVars, code, term_rename o _ h, DeBruijn.liftN,
      ih (extend_rename (extend_rename h _) _)]
  | case _ _ _ l r =>
    simp only [LambdaSSA.Region.renameVars, code, term_rename o _ h, l (extend_rename h _),
      r (extend_rename h _)]
  | cfg _ _ _ e b => simp only [LambdaSSA.Region.renameVars, code, e h, b _ (extend_rename h _)]

private theorem project (i : Fin k) (a : LambdaSSA.Tm Φ) :
    term o env (Expr.project i a) = o.project i (term o env a) := by
  induction k generalizing a with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k => exact Fin.cases rfl (fun j => ih j (.let₂ a (.var 0))) i

private theorem inject (i : Fin k) (a : LambdaSSA.Tm Φ) :
    term o env (tag .inl .inr i a) = o.inject i (term o env a) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      refine Fin.cases rfl (fun j => ?_) i
      exact congrArg (fun x => o.thenDo x fun y => o.ret (Value.inr y)) (ih j)

private theorem skip (env : Env α) (tmp x : Value α) :
    ∀ i, extend (extend env tmp) x (DeBruijn.lift Nat.succ i) = extend env x i :=
  extend_rename (fun _ => rfl) x

variable (pureStep : ∀ {A : Type v} (x : Value α) (f : Value α → M A), o.thenDo (o.ret x) f = f x)
include pureStep

private theorem expr_dispatch (a : LambdaSSA.Tm Φ) (b : Fin k → LambdaSSA.Tm Φ) :
    term o env (Expr.dispatch a b) =
      o.thenDo (term o env a) (o.select fun i x => term o (extend env x) (b i)) := by
  induction k generalizing env a with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | _ | k
    · rfl
    · rfl
    · rw [Expr.dispatch, term, Operations.select]
      simp only [ih, term, pureStep, term_rename o _ (skip env _ _)]
      rfl

theorem term_expand (a : Expr p Φ) : term o env a.expand = o.expr env a := by
  induction a generalizing env with
  | tuple _ args ih =>
    rw [Expr.expand, fold_map (term o env) _ _ o.pair (fun _ _ => rfl)]
    simp only [Function.comp_def, term, ih, Operations.expr]
  | _ => simp_all only [Expr.expand, term, Operations.expr, inject, project, expr_dispatch o pureStep]

variable (emptyStep : ∀ (env : Env α) (a : LambdaSSA.Tm Φ),
  code o env (.cfg (.br 0 (.abort a)) 1 (fun _ => .br 0 .unit)) = o.thenDo (term o env a) fun _ => o.stuck)
include emptyStep

private theorem region_dispatch (a : LambdaSSA.Tm Φ) (b : Fin k → LambdaSSA.Region Φ) :
    code o env (Region.dispatch a b) =
      o.thenDo (term o env a) (o.select fun i x => code o (extend env x) (b i)) := by
  induction k generalizing env a with
  | zero => exact emptyStep env a
  | succ k ih =>
    rcases k with _ | _ | k
    · rfl
    · rfl
    · rw [Region.dispatch, code, Operations.select]
      simp only [ih, term, pureStep, code_rename o _ (skip env _ _)]
      rfl

theorem code_expand (r : Region p Φ) : code o env r.expand = o.region env r := by
  induction r generalizing env <;>
    simp_all only [Region.expand, code, Operations.region, region_dispatch o pureStep emptyStep,
      term_expand o pureStep]

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested
