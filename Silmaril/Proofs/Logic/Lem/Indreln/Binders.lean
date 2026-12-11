module

public import Silmaril.Logic.Lem.Indreln.Binders.Defs

public section

namespace Silmaril.Logic.Lem.Indreln.Proofs

open Core Binders

variable {T : TypeModel} {n d k l : Nat} {F : Fragment} {Γ : Ctx n d} {Δ : Ctx n k} {Θ : Ctx n l}
  {a : Ty n} (M : Model F) (δ : TyEnv n)

theorem eval_global (ρ : Env δ Γ) (c : F.Const ⟨n, a⟩) :
    (global c).eval M δ ρ = M _ c δ :=
  eq_of_heq ((Ref.mk ⟨n, a⟩ c Ty.param).eval_term a.subst_id M δ ρ)

theorem eval_var (r : Ren Γ Δ) (ρ : Env δ Δ) (i : Fin d) :
    (r.var i).eval M δ ρ = r.pull ρ i := by
  have step (j : Fin k) (t : Ty n) (h : Δ j = t) :
      (h ▸ Term.var j : Term F Δ t).eval M δ ρ = h ▸ ρ j := by cases h; rfl
  exact step _ _ (r i).2

theorem pull_comp (r : Ren Γ Δ) (s : Ren Δ Θ) (ρ : Env δ Θ) :
    (r.comp s).pull ρ = r.pull (s.pull ρ) := by
  funext i
  have step (a b c : Ty n) (h : a = b) (k : b = c) (x : Val δ a) :
      (h.trans k) ▸ x = (k ▸ h ▸ x : Val δ c) := by cases h; cases k; rfl
  exact step _ _ _ (s (r i).1).2 (r i).2 (ρ (s (r i).1).1)

private theorem pull_push (r : Ren Γ Δ) (ρ : Env δ Δ) (x : Val δ a) :
    (r.push a).pull (ρ.push x) = (r.pull ρ).push x := by
  funext i
  cases i using Fin.cases <;> rfl

theorem eval_rename (t : Term F Γ a) (r : Ren Γ Δ) (ρ : Env δ Δ) :
    (rename r t).eval M δ ρ = t.eval M δ (r.pull ρ) := by
  induction t generalizing k with
  | var i => exact eval_var M δ r ρ i
  | global _ | bool _ => rfl
  | app t u ht hu => simp only [rename, Term.eval, ht, hu]
  | lam t ht =>
      funext x
      simp only [rename, Term.eval, ht, pull_push]

theorem pull_outer (ρ : Env δ Γ) (xs : Env δ Δ) :
    (outer Γ Δ).pull (extend ρ xs) = ρ := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
      funext i
      exact congrFun (ih (ρ.push (xs 0)) (Fin.tail xs)) i.succ

theorem pull_inner (ρ : Env δ Γ) (xs : Env δ Δ) :
    (inner Γ Δ).pull (extend ρ xs) = xs := by
  induction k generalizing d with
  | zero => exact funext fun i => i.elim0
  | succ k ih =>
      funext i
      cases i using Fin.cases with
      | zero => exact congrFun (pull_outer δ (ρ.push (xs 0)) (Fin.tail xs)) 0
      | succ i => exact congrFun (ih (ρ.push (xs 0)) (Fin.tail xs)) i

theorem eval_lams (t : Term F (under Γ Δ) .bool) (ρ : Env δ Γ) (xs : Env δ Δ) :
    applyPred Δ ((lams Δ t).eval M δ ρ) xs = t.eval M δ (extend ρ xs) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => exact ih t (ρ.push (xs 0)) (Fin.tail xs)

end Silmaril.Logic.Lem.Indreln.Proofs
