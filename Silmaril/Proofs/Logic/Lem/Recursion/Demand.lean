module

public import Silmaril.Logic.Lem.Recursion.Demand.Defs
import Silmaril.Logic.Lem.Directives.Inline.Thms
import Silmaril.Logic.Lem.Indreln.Binders.Thms

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core Directives Indreln.Binders

variable {F : Fragment} {n k d l : Nat} {S : Signature n k} {Γ : Ctx n d} {Δ : Ctx n l} {a b : Ty n}

open Body

section

variable {I : TypeModel} {δ : TyEnv n} {m : Type → Type} [Monad m]
  (M : Model F) (f : Table S δ m)

private theorem eval_push (σ : Inline.Sub F Γ Δ) (ρ : Env δ Δ) (v : Val δ a) :
    (fun i => (σ.push a i).eval M δ (ρ.push v)) =
      Env.push (fun i => (σ i).eval M δ ρ) v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact eval_rename M δ (σ j) (Inline.shift Δ a) (ρ.push v)

theorem run_subst (t : Body F S Γ b) (σ : Inline.Sub F Γ Δ) (ρ : Env δ Δ) :
    (t.subst σ).run M f ρ = t.run M f (fun i => (σ i).eval M δ ρ) := by
  induction t generalizing l with
  | ret => simp only [subst, run, Inline.eval_subst]
  | branch _ _ _ y z => simp only [subst, run, y, z]; rw [Inline.eval_subst]
  | call _ _ _ ih => simp only [subst, run, ih, eval_push]; rw [Inline.eval_subst]

theorem run_weaken (t : Body F S Γ b) (ρ : Env δ Γ) (v : Val δ a) :
    (t.weaken a).run M f (ρ.push v) = t.run M f ρ :=
  run_subst M f t _ _

theorem run_choose [LawfulMonad m] {d : Nat} {Γ : Ctx n d} (t : Body F S Γ .bool) (y z : Body F S Γ b) (ρ : Env δ Γ) :
    (t.choose y z).run M f ρ =
      (t.run M f ρ >>= fun v => if (show Bool from v) then y.run M f ρ else z.run M f ρ) := by
  cases t with
  | ret c => simp only [choose, run, pure_bind]
  | branch c u v =>
    simp only [choose, run]
    split <;> apply run_choose
  | call i x next =>
    simp only [choose, run, bind_assoc, run_choose next, run_weaken]

end

variable {I : TypeModel} {F : Fragment} {n k d : Nat} {S : Signature n k} {Γ : Ctx n d}
    {b : Ty n} {data : Hom Data.fragment F} {t : Term (F.sum S.fragment) Γ b} {r : Body F S Γ b}

theorem demand_eval (h : Demand data S t r) (M : Model (F.sum S.fragment))
    (std : (M.reduct Hom.left).reduct data = Data.model) (δ : TyEnv n) (ρ : Env δ Γ) :
    t.eval M δ ρ = r.run (M.reduct Hom.left) (S.table (M.reduct Hom.right) δ) ρ := by
  induction h with
  | ordinary h => exact h.eval M δ ρ
  | branch _ _ _ hp hy hn =>
    have e : M.reduct (data.comp Hom.left) = Data.model := std
    simp only [conditional, Term.eval, Term.eval_map, e, hp, hy, hn, run_choose]
    rfl
  | applied i u arg =>
    simp only [Signature.apply, Term.eval, Term.eval_map, Signature.eval_function,
      applyResult, run, eval_rename]
    rfl
  | call i arg _ ih =>
    rw [Term.eval_letIn, ih]
    simp only [Signature.apply, Term.eval, Term.eval_map, Signature.eval_function]
    rfl

end Silmaril.Logic.Lem.Recursion.Proofs
