module

public import Silmaril.SSA.IndexedLambdaSSA.Layout.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Thms
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout

/-! # Transport a producer's finite result and preserve its final state -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w x y

variable {p : Profile} {Φ : Type u} {α : Type v} {σ : Type w} {ν : Type x} {τ : Type y}
  {k l n : Nat} (src : Spelling p k) (dst : Spelling p l) (e : Fin l ≃ Fin k)
  {size : Fin k → Nat} (row : ∀ i, Spelling p (size i)) (flat : (Σ i, Fin (size i)) ≃ Fin l)

variable {instr : Φ → Value α → σ → Value α → σ → Prop} {s t : σ}

namespace Expr

variable {a : Expr p Φ} {env : LambdaSSA.Semantics.Env α}

theorem eval_permuteProd (xs : Fin k → Value α) (h : Expr.Eval instr env a s (pack xs) t) :
    Expr.Eval instr env (Expr.permuteProd src dst e a) s (pack (xs ∘ e)) t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout.permuteProdExpr src dst e xs h

theorem eval_permuteSum (i : Fin k) (x : Value α)
    (h : Expr.Eval instr env a s (variant i x) t) :
    Expr.Eval instr env (Expr.permuteSum src dst e a) s (variant (e.symm i) x) t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout.permuteSumExpr src dst e i x h

theorem eval_flattenProd (xs : (Σ i, Fin (size i)) → Value α)
    (h : Expr.Eval instr env a s (pack (fun i => pack (fun j => xs ⟨i, j⟩))) t) :
    Expr.Eval instr env (Expr.flattenProd src dst row flat a) s (pack (xs ∘ flat.symm)) t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout.flattenProdExpr src dst row flat xs h

theorem eval_flattenSum (i : Fin k) (j : Fin (size i)) (x : Value α)
    (h : Expr.Eval instr env a s (variant i (variant j x)) t) :
    Expr.Eval instr env (Expr.flattenSum src dst row flat a) s (variant (flat ⟨i, j⟩) x) t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout.flattenSumExpr src dst row flat i j x h

end Expr

namespace Iter

variable {a : Iter p ν Φ n} {free : ν → Value α} {bound : Fin n → Value α}

theorem eval_permuteProd (xs : Fin k → Value α) (h : Iter.Eval instr free bound a s (pack xs) t) :
    Iter.Eval instr free bound (Iter.permuteProd src dst e a) s (pack (xs ∘ e)) t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout.permuteProdIter src dst e xs h

theorem eval_permuteSum (i : Fin k) (x : Value α)
    (h : Iter.Eval instr free bound a s (variant i x) t) :
    Iter.Eval instr free bound (Iter.permuteSum src dst e a) s (variant (e.symm i) x) t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout.permuteSumIter src dst e i x h

theorem eval_flattenProd (xs : (Σ i, Fin (size i)) → Value α)
    (h : Iter.Eval instr free bound a s (pack (fun i => pack (fun j => xs ⟨i, j⟩))) t) :
    Iter.Eval instr free bound (Iter.flattenProd src dst row flat a) s (pack (xs ∘ flat.symm)) t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout.flattenProdIter src dst row flat xs h

theorem eval_flattenSum (i : Fin k) (j : Fin (size i)) (x : Value α)
    (h : Iter.Eval instr free bound a s (variant i (variant j x)) t) :
    Iter.Eval instr free bound (Iter.flattenSum src dst row flat a) s (variant (flat ⟨i, j⟩) x) t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Layout.flattenSumIter src dst row flat i j x h

end Iter

end Silmaril.SSA.IndexedLambdaSSA
