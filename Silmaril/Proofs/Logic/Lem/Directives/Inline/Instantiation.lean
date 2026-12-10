module

public import Silmaril.Logic.Lem.Directives.Inline.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Inline.Proofs

open Core

variable {F G : Fragment} {T : TypeModel} {m n d : Nat} {Γ : Ctx n d} {Δ : Ctx m d}
  {a : Ty n} (M : Model F) (δ : TyEnv m) (σ : Fin n → Ty m)

private theorem app_heq {A B C D : Type} (ha : A = C) (hb : B = D)
    {f : A → B} {g : C → D} {x : A} {y : C}
    (hf : HEq f g) (hx : HEq x y) : HEq (f x) (g y) := by
  cases ha; cases hb; cases hf; cases hx; rfl

private theorem lam_heq {A B C D : Type} (ha : A = C) (hb : B = D)
    {f : A → B} {g : C → D}
    (h : ∀ x y, HEq x y → HEq (f x) (g y)) : HEq f g := by
  cases ha; cases hb
  exact heq_of_eq (funext fun x => eq_of_heq (h x x .rfl))

private theorem var_heq (ρ : Env δ Δ) (i : Fin d) (b : Ty m) (h : Δ i = b) :
    HEq ((h ▸ Term.var i : Term F Δ b).eval M δ ρ) (ρ i) := by cases h; rfl

theorem eval_instantiate (t : Term F Γ a) (h : InstCtx σ Γ Δ)
    (ρ : Env δ Δ) (η : Env (fun i => (σ i).denote δ) Γ)
    (e : ∀ i, HEq (ρ i) (η i)) :
    HEq ((instantiate σ h t).eval M δ ρ) (t.eval M (fun i => (σ i).denote δ) η) := by
  have carrier (a : Ty n) : Val δ (a.subst σ) = Val (fun i => (σ i).denote δ) a :=
    congrArg HOL.Pointed.carrier (a.denote_subst σ δ)
  induction t with
  | var i => exact (var_heq M δ ρ i _ (h i)).trans (e i)
  | global r =>
    refine ((instRef σ r).eval_term _ M δ ρ).trans ?_
    have args : (fun i => ((r.args i).subst σ).denote δ) =
        (fun i => (r.args i).denote (fun j => (σ j).denote δ)) :=
      funext fun i => (r.args i).denote_subst σ δ
    change HEq (M _ r.sym (fun i => ((r.args i).subst σ).denote δ)) _
    rw [args]
    exact (r.eval_term rfl M _ η).symm
  | bool _ => rfl
  | app t u ht hu => exact app_heq (carrier _) (carrier _) (ht h ρ η e) (hu h ρ η e)
  | lam t ht =>
    refine lam_heq (carrier _) (carrier _) fun x y hxy => ht (h.push _) (ρ.push x) (η.push y) ?_
    intro i
    cases i using Fin.cases with
    | zero => exact hxy
    | succ i => exact e i

theorem represents_definitions (defs : Definitions F G) :
    Represents (definitions (n := n) defs) (defs.extend M) M := by
  rintro δ ⟨s, c, σ⟩
  cases c with
  | inl _ => rfl
  | inr c =>
    apply eq_of_heq
    refine (eval_instantiate M δ σ (defs s c) _ _ (fun i => i.elim0) (fun i => i.elim0)).trans ?_
    exact (cast_heq _ _).symm

theorem represents_rules (rules : Rules F) (h : rules.Agrees M) :
    Represents (rules.templates (n := n)) M M := by
  rintro δ ⟨s, c, σ⟩
  cases hr : rules s c with
  | none => simp only [Rules.templates, hr]; rfl
  | some body =>
    simp only [Rules.templates, hr]
    apply eq_of_heq
    refine (eval_instantiate M δ σ body _ _ (fun i => i.elim0) (fun i => i.elim0)).trans ?_
    exact (heq_of_eq (congrFun (h s c body hr) _)).trans (cast_heq _ _).symm

end Silmaril.Logic.Lem.Directives.Inline.Proofs
