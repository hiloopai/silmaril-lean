module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Read

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Proofs
open Core Elaboration

variable {w : World} {t : Surface.Target} {n m : Nat} {Γ : Ctx n m} {a : Ty n}

theorem pure {e} {u : Term w.frag Γ a} (h : Examples.Combinator t e a u)
    (M N : @Model w.types w.frag) (δ : TyEnv n) :
    letI := w.types
    u.eval M δ = u.eval N δ := by cases h <;> rfl

private theorem neg (x : Bool) : ¬ x = true ↔ (!x) = true := by cases x <;> decide

theorem quote {text} (q : Quote w t Γ text a) (M : @Model w.types w.frag) (δ : TyEnv n) :
    letI := w.types
    q.term.eval w.runtime δ = q.value M δ := by
  let _ := w.types
  cases q with
  | combinator b h => exact pure h w.runtime M δ
  | neg L h =>
    funext ρ x
    apply Bool.eq_iff_iff.mpr
    exact (Sugar.eval_neg L δ (ρ.push (a := .bool) x) (.var 0)).trans (neg x)
  | binary L op h =>
    classical
    funext ρ x y
    apply Bool.eq_iff_iff.mpr
    exact (Sugar.eval_binary L δ ρ op x y).trans (decide_eq_true_iff).symm

theorem prefix_eval {D : TypeModel} {F : Fragment} (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ)
    {k} {as : Fin k → Ty n} (f : Term F Γ (Ty.arrows as a)) (xs : ∀ i, Term F Γ (as i)) :
    (applyPrefix f xs).eval M δ ρ = (Term.apps f xs).eval M δ ρ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [applyPrefix, ih, Term.eval_apps, Term.eval_apps]
    exact congrArg (fun v => Curried.uncurry δ (fun i => as i.succ) a v (fun i => (xs i.succ).eval M δ ρ))
      (Inline.eval_apply M δ f (xs 0) ρ)

theorem applied_eval (q : External.Prefix m) (b : Term w.frag Fin.elim0 (Ty.arrows q.domains q.result))
    {D : TypeModel} (M : Model w.frag)
    (δ : TyEnv q.params.length) (ρ : Env δ q.domains) :
    (applied q b).eval M δ ρ = Curried.uncurry δ q.domains q.result (b.value M δ) ρ := by
  change (applyPrefix (Inline.subst (fun i => i.elim0) b) Term.var).eval M δ ρ = _
  rw [prefix_eval, Term.eval_apps, Inline.eval_subst]
  have empty : (fun (i : Fin 0) => (i.elim0 : Term w.frag q.domains (Fin.elim0 i)).eval M δ ρ) =
      (fun i : Fin 0 => i.elim0) := funext fun i => i.elim0
  rw [empty]
  rfl

end Silmaril.Logic.Lem.Directives.Linker.Whole.Proofs
