module

public import Silmaril.SSA.IndexedLambdaSSA.Layout.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Thms

/-! # State-preserving routing of packed fields -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout

open Silmaril.SSA.IndexedLambdaSSA
open Silmaril.Isotope

universe u v w x y

variable {p : Profile} {Φ : Type u} {α : Type v} {σ : Type w} {ν : Type x} {τ : Type y}
  {k l n : Nat} (src : Spelling p k) (dst : Spelling p l) (e : Fin l ≃ Fin k)
  {size : Fin k → Nat} (row : ∀ i, Spelling p (size i)) (flat : (Σ i, Fin (size i)) ≃ Fin l)

variable {instr : Φ → Value α → σ → Value α → σ → Prop} {s t : σ}

private theorem sequence_same {xs : Fin k → Value α} {f : Fin k → σ → Value α → σ → Prop}
    (h : ∀ i, f i s (xs i) s) : Sequence f s xs s := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨s, h 0, ih (fun i => h i.succ)⟩

section Expr

variable {a : Expr p Φ} {env : LambdaSSA.Semantics.Env α}

theorem permuteProdExpr (xs : Fin k → Value α) (h : Expr.Eval instr env a s (pack xs) t) :
    Expr.Eval instr env (Expr.permuteProd src dst e a) s (pack (xs ∘ e)) t := by
  refine .let₁ h ((Expr.eval_tuple dst _).mpr ⟨xs ∘ e, sequence_same ?_, rfl⟩)
  intro i
  exact (Expr.eval_get src _ _).mpr ⟨pack xs, .var, (selects_pack _ _ _).mpr rfl⟩

theorem permuteSumExpr (i : Fin k) (x : Value α)
    (h : Expr.Eval instr env a s (variant i x) t) :
    Expr.Eval instr env (Expr.permuteSum src dst e a) s (variant (e.symm i) x) t := by
  refine (Expr.eval_match src _ _).mpr ⟨i, x, t, h, ?_⟩
  exact (Expr.eval_inj dst _ _).mpr ⟨x, .var, rfl⟩

theorem flattenProdExpr (xs : (Σ i, Fin (size i)) → Value α)
    (h : Expr.Eval instr env a s (pack (fun i => pack (fun j => xs ⟨i, j⟩))) t) :
    Expr.Eval instr env (Expr.flattenProd src dst row flat a) s (pack (xs ∘ flat.symm)) t := by
  refine .let₁ h ((Expr.eval_tuple dst _).mpr ⟨xs ∘ flat.symm, sequence_same ?_, rfl⟩)
  intro i
  let j := flat.symm i
  refine (Expr.eval_get (row j.1) j.2 _).mpr
    ⟨pack (fun z => xs ⟨j.1, z⟩), ?_, (selects_pack _ _ _).mpr rfl⟩
  exact (Expr.eval_get src j.1 _).mpr ⟨_, .var, (selects_pack _ _ _).mpr rfl⟩

theorem flattenSumExpr (i : Fin k) (j : Fin (size i)) (x : Value α)
    (h : Expr.Eval instr env a s (variant i (variant j x)) t) :
    Expr.Eval instr env (Expr.flattenSum src dst row flat a) s (variant (flat ⟨i, j⟩) x) t := by
  refine (Expr.eval_match src _ _).mpr ⟨i, _, t, h, ?_⟩
  refine (Expr.eval_match (row i) _ _).mpr ⟨j, x, t, .var, ?_⟩
  exact (Expr.eval_inj dst _ _).mpr ⟨x, .var, rfl⟩

end Expr

section Iter

variable {a : Iter p ν Φ n} {free : ν → Value α} {bound : Fin n → Value α}

theorem permuteProdIter (xs : Fin k → Value α) (h : Iter.Eval instr free bound a s (pack xs) t) :
    Iter.Eval instr free bound (Iter.permuteProd src dst e a) s (pack (xs ∘ e)) t := by
  refine .let₁ h ((Iter.eval_tuple dst _).mpr ⟨xs ∘ e, sequence_same ?_, rfl⟩)
  intro i
  exact (Iter.eval_get src _ _).mpr ⟨pack xs, .bv, (selects_pack _ _ _).mpr rfl⟩

theorem permuteSumIter (i : Fin k) (x : Value α)
    (h : Iter.Eval instr free bound a s (variant i x) t) :
    Iter.Eval instr free bound (Iter.permuteSum src dst e a) s (variant (e.symm i) x) t := by
  refine (Iter.eval_match src _ _).mpr ⟨i, x, t, h, ?_⟩
  exact (Iter.eval_inj dst _ _).mpr ⟨x, .bv, rfl⟩

theorem flattenProdIter (xs : (Σ i, Fin (size i)) → Value α)
    (h : Iter.Eval instr free bound a s (pack (fun i => pack (fun j => xs ⟨i, j⟩))) t) :
    Iter.Eval instr free bound (Iter.flattenProd src dst row flat a) s (pack (xs ∘ flat.symm)) t := by
  refine .let₁ h ((Iter.eval_tuple dst _).mpr ⟨xs ∘ flat.symm, sequence_same ?_, rfl⟩)
  intro i
  let j := flat.symm i
  refine (Iter.eval_get (row j.1) j.2 _).mpr
    ⟨pack (fun z => xs ⟨j.1, z⟩), ?_, (selects_pack _ _ _).mpr rfl⟩
  exact (Iter.eval_get src j.1 _).mpr ⟨_, .bv, (selects_pack _ _ _).mpr rfl⟩

theorem flattenSumIter (i : Fin k) (j : Fin (size i)) (x : Value α)
    (h : Iter.Eval instr free bound a s (variant i (variant j x)) t) :
    Iter.Eval instr free bound (Iter.flattenSum src dst row flat a) s (variant (flat ⟨i, j⟩) x) t := by
  refine (Iter.eval_match src _ _).mpr ⟨i, _, t, h, ?_⟩
  refine (Iter.eval_match (row i) _ _).mpr ⟨j, x, t, .bv, ?_⟩
  exact (Iter.eval_inj dst _ _).mpr ⟨x, .bv, rfl⟩

end Iter

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout
