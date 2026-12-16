module

public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Thms
public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Thms
import Silmaril.Proofs.SSA.IndexedLambdaSSA.PureSubstitution

/-!
# Substitution of already computed values

The hypotheses concern all finite outcomes from every state. They do not
rule out a separate primitive fault or divergence.
-/

public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w x

variable {p : Profile} {Φ : Type u} {α : Type v} {σ : Type w} {ν : Type x} {k n : Nat}

variable {instr : Φ → Value α → σ → Value α → σ → Prop} {env dst : LambdaSSA.Semantics.Env α}
  {θ : Nat → Expr p Φ} {s t : σ} {v : Value α} {l : Nat}

theorem Expr.eval_subst (a : Expr p Φ)
    (h : ∀ i s v t, Expr.Eval instr dst (θ i) s v t ↔ v = env i ∧ t = s) :
    Expr.Eval instr dst (a.subst θ) s v t ↔ Expr.Eval instr env a s v t := by
  simp only [Expr.Eval, Expr.expand_subst]
  exact Silmaril.Proofs.SSA.IndexedLambdaSSA.Substitution.expr a.expand h

theorem Region.eval_subst (r : Region p Φ)
    (h : ∀ i s v t, Expr.Eval instr dst (θ i) s v t ↔ v = env i ∧ t = s) :
    Region.Eval instr dst (r.subst θ) s l v t ↔ Region.Eval instr env r s l v t := by
  simp only [Region.Eval, Region.expand_subst]
  exact Silmaril.Proofs.SSA.IndexedLambdaSSA.Substitution.region r.expand h

theorem Iter.eval_subst {m : Nat} {free : ν → Value α} {values : Fin n → Value α}
    {bound : Fin m → Value α} {θ : Fin n → Iter p ν Φ m} (a : Iter p ν Φ n)
    (h : LetIter.Semantics.PureSubst instr free bound (fun i => (θ i).expand) values) :
    Iter.Eval instr free bound (a.subst θ) s v t ↔ Iter.Eval instr free values a s v t := by
  simp only [Iter.Eval, Iter.expand_subst]
  exact LetIter.Semantics.Eval.bsubst_iff h

end Silmaril.SSA.IndexedLambdaSSA
