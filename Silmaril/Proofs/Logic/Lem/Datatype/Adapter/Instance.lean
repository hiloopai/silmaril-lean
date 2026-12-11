module

public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Branch.Proofs
open Core

theorem app {A B C D : Type} (a : A = C) (b : B = D)
    {f : A → B} {g : C → D} (e : HEq f g) {x : A} {y : C} (u : HEq x y) :
    HEq (f x) (g y) := by
  cases a; cases b; cases e; cases u
  rfl

variable {D : TypeModel} {n d m k : Nat}

private theorem uncurry (ts : Fin k → Ty m) (r : Ty m) (σ : Fin m → Ty n) (δ : TyEnv n)
    (f : Val δ (Ty.arrows (fun j => (ts j).subst σ) (r.subst σ)))
    (g : Val (fun j => (σ j).denote δ) (Ty.arrows ts r)) (e : HEq f g)
    (xs : Curried.Args δ (fun j => (ts j).subst σ))
    (ys : Curried.Args (fun j => (σ j).denote δ) ts) (same : ∀ j, HEq (xs j) (ys j)) :
    HEq (Curried.uncurry _ _ _ f xs) (Curried.uncurry _ _ _ g ys) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    let tail := fun (i : Fin k) => ts i.succ
    have h := (Ty.arrows tail r).denote_subst σ δ
    rw [Ty.subst_arrows] at h
    exact ih tail _ _ (app (congrArg HOL.Pointed.carrier ((ts 0).denote_subst σ δ))
      (congrArg HOL.Pointed.carrier h) e (same 0)) _ _ (fun j => same j.succ)

variable (b : Branch D n) {F : Fragment} {M : @Model D F} (f : Pattern.Includes M b.law.model)
  {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ)

theorem op {a} (o : b.group.Op b.sizes b.index b.tag a) :
    HEq ((Group.useOp f _ _ _ b.args o).eval M δ ρ) (b.law.evalOp (b.params δ) o) := by
  rw [Group.useOp, Term.eval_map, f.agrees]
  exact Group.Op.eval_term _ o _ _ _

private theorem transport {a t : Ty n} (e : a = t) (u : Term F Γ a) :
    HEq ((e ▸ u).eval M δ ρ) (u.eval M δ ρ) := by cases e; rfl

theorem introduction (xs : Curried.Args δ b.arg) :
    Curried.uncurry δ b.arg b.self ((b.intro f).eval M δ ρ) xs = b.build δ xs := by
  have e := (transport (M := M) δ ρ (Ty.subst_arrows b.fields _ b.args)
    (Group.useOp f _ _ _ b.args .ctor)).trans (op b f δ ρ .ctor)
  have u := uncurry b.fields _ b.args δ _ _ e xs _ (fun j =>
    (cast_heq (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args δ)) (xs j)).symm)
  change HEq _ (Curried.uncurry _ _ _ (Curried.curry _ _ _ _) _) at u
  rw [Curried.uncurry_curry] at u
  exact eq_of_heq (u.trans (cast_heq _ _).symm)

theorem selection (x : Term F Γ b.self) (j : b.Slot) :
    (b.get f x j).eval M δ ρ = b.project δ (x.eval M δ ρ) j := by
  have u := app (b.self_carrier δ) (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args δ))
    (op b f δ ρ (.get j)) (cast_heq (b.self_carrier δ) (x.eval M δ ρ)).symm
  exact eq_of_heq (u.trans (cast_heq _ _).symm)

theorem eta (single : ∀ c, c = b.tag) (x : Val δ b.self) :
    b.build δ (b.project δ x) = x := by
  unfold build project
  simp only [cast_cast, cast_eq]
  rw [b.law.record_eta _ _ _ _ _ single, cast_cast, cast_eq]

end Silmaril.Logic.Lem.Datatype.Adapter.Branch.Proofs
