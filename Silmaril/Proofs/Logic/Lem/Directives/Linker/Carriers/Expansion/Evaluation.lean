module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Defs
import Silmaril.Logic.HOLLight.Semantics.TypeSubstitution

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Proofs
open Core

variable {n d : Nat} {Γ Δ : Ctx n d} {a : Ty n} {F : Fragment} {r : Table} {D : TypeModel}

theorem table_agrees {heads} (bs : List (Binding D heads)) : Agrees (table bs) D := by
  induction bs with
  | nil => intro c ν δ; rfl
  | cons b bs ih =>
    intro c ν δ
    by_cases e : b.head = c
    · subst c
      simp only [table, ↓reduceDIte]
      exact (denote ih b.rhs δ).trans (b.law ν δ).symm
    · simpa [table, e] using ih c ν δ

private theorem lam_eq {A B C E : Type} (ha : A = C) (hb : B = E)
    {f : A → B} {g : C → E} (h : ∀ x y, HEq x y → HEq (f x) (g y)) : HEq f g := by
  cases ha; cases hb
  exact heq_of_eq (funext fun x => eq_of_heq (h x x .rfl))

private theorem var_eq (M : @Model D F) (δ : TyEnv n) (ρ : @Env _ _ D δ Γ) (i : Fin d) (h : Γ i = a) :
    HEq ((h ▸ Term.var i : Term F Γ a).eval M δ ρ) (ρ i) := by cases h; rfl

theorem eval (ok : Agrees r D) (M : @Model D F) (δ : TyEnv n) (h : Context r Γ Δ)
    (t : Term F Γ a) (ρ : @Env _ _ D δ Δ) (η : @Env _ _ D δ Γ) (same : ∀ i, HEq (ρ i) (η i)) :
    HEq ((term r h t).eval (model ok M) δ ρ) (t.eval M δ η) := by
  let _ := D
  induction t with
  | var i => exact (var_eq (model ok M) δ ρ i (h i)).trans (same i)
  | global c =>
    refine ((ref r c).eval_term _ (model ok M) δ ρ).trans ?_
    have args : (fun i => (type r (c.args i)).denote δ) = (fun i => (c.args i).denote δ) :=
      funext fun i => denote ok (c.args i) δ
    refine (cast_heq _ _).trans ?_
    change HEq (M c.scheme c.sym (fun i => (type r (c.args i)).denote δ)) _
    rw [args]
    exact (c.eval_term rfl M δ η).symm
  | bool _ => rfl
  | app f x hf hx =>
    exact HOLLight.TypeSubstitution.heq_apply (carrier ok _ δ) (carrier ok _ δ)
      (hf h ρ η same) (hx h ρ η same)
  | lam body ih =>
    refine lam_eq (carrier ok _ δ) (carrier ok _ δ) fun x y hxy =>
      ih (h.push _) (ρ.push x) (η.push y) ?_
    exact Fin.cases hxy same

theorem equation {p q : Term F Γ a} (ok : Agrees r D) (M : @Model D F) (δ : TyEnv n)
    (h : Context r Γ Δ) :
    (∀ ρ, (term r h p).eval (model ok M) δ ρ = (term r h q).eval (model ok M) δ ρ) ↔
      ∀ η, p.eval M δ η = q.eval M δ η := by
  constructor
  · intro equal η
    let ρ := env ok h δ η
    have hp := eval ok M δ h p ρ η (fun _ => cast_heq _ _)
    have hq := eval ok M δ h q ρ η (fun _ => cast_heq _ _)
    exact eq_of_heq (hp.symm.trans ((heq_of_eq (equal ρ)).trans hq))
  · intro equal ρ
    let η : @Env _ _ D δ Γ :=
      fun i => cast ((congrArg (@Val _ D δ) (h i)).trans (carrier ok _ δ)) (ρ i)
    have hp := eval ok M δ h p ρ η (fun _ => (cast_heq _ _).symm)
    have hq := eval ok M δ h q ρ η (fun _ => (cast_heq _ _).symm)
    exact eq_of_heq (hp.trans ((heq_of_eq (equal η)).trans hq.symm))

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Proofs
