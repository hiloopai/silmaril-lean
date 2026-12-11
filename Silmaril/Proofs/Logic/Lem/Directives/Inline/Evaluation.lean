module

public import Silmaril.Logic.Lem.Directives.Inline.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Inline.Proofs

open Core Indreln.Binders

variable {F G : Fragment} {T : TypeModel} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
  {a b : Ty n} (M : Model F) (δ : TyEnv n)

private theorem eval_push (s : Sub F Γ Δ) (ρ : Env δ Δ) (x : Val δ a) :
    (fun i => (s.push a i).eval M δ (ρ.push x)) =
      Env.push (fun i => (s i).eval M δ ρ) x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact eval_rename M δ (s i) (shift Δ a) (ρ.push x)

theorem eval_subst (t : Term F Γ a) (s : Sub F Γ Δ) (ρ : Env δ Δ) :
    (subst s t).eval M δ ρ = t.eval M δ (fun i => (s i).eval M δ ρ) := by
  induction t generalizing k with
  | var _ | bool _ | global _ => rfl
  | app t u ht hu => simp only [subst, Term.eval, ht, hu]
  | lam t ht =>
    funext x
    simp only [subst, Term.eval, ht, eval_push]

theorem eval_apply (f : Term F Γ (.arr a b)) (x : Term F Γ a) (ρ : Env δ Γ) :
    (apply f x).eval M δ ρ = f.eval M δ ρ (x.eval M δ ρ) := by
  unfold apply
  split
  · rw [eval_subst]
    apply congrArg
    funext i
    cases i using Fin.cases <;> rfl
  · rfl

private theorem eval_etaBody (f : Term F Γ (.arr a b)) (ρ : Env δ Γ) (x : Val δ a) :
    (etaBody f).eval M δ (ρ.push x) = f.eval M δ ρ x := by
  unfold etaBody
  split
  · rfl
  · exact congrFun (eval_rename M δ f (shift Γ a) (ρ.push x)) x

theorem eval_eta (t : Term F Γ a) (ρ : Env δ Γ) :
    (eta t).eval M δ ρ = t.eval M δ ρ := by
  induction a generalizing d with
  | arr _ _ _ ih =>
    exact funext fun x => (ih (etaBody t) (ρ.push x)).trans (eval_etaBody M δ t ρ x)
  | _ => rfl

theorem eval_expand {rep : Templates F G n} {N : Model G}
    (h : Represents rep M N) (t : Term F Γ a) (ρ : Env δ Γ) :
    (expand rep t).eval N δ ρ = t.eval M δ ρ := by
  induction t with
  | var _ | bool _ => rfl
  | global r =>
    rw [expand, eval_rename]
    have he : Ren.pull (fun i => i.elim0 : Ren Fin.elim0 _) ρ = (fun i => i.elim0) :=
      funext fun i => i.elim0
    rw [he]
    exact h δ r
  | lam t ht => exact funext fun x => ht (ρ.push x)
  | app t u ht hu => simp only [expand, eval_apply, Term.eval, ht, hu]

end Silmaril.Logic.Lem.Directives.Inline.Proofs
