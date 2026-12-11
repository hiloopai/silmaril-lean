module

public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Patterns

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

variable (b : Focus D n) {F : Fragment} {M : @Model D F} (f : Pattern.Includes M b.law.model)
  {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ)

theorem focusOp {a} (o : b.Op a) :
    HEq ((b.useOp f o).eval M δ ρ)
      (o.eval (b.params δ) (b.law.make b.index b.sizes (b.params δ) b.tag)
        (b.law.test b.index b.sizes (b.params δ) b.tag) (b.law.select b.index b.sizes (b.params δ) b.tag)) := by
  let z := b.law.symbol b.index b.sizes b.tag o
  let r : Ref b.law.fragment n := ⟨_, z, b.args⟩
  change HEq (r.eval (M.reduct f.hom) δ) _
  rw [f.agrees, ← Interpretation.eval]
  exact cast_heq _ _

private theorem transport {a t : Ty n} (e : a = t) (u : Term F Γ a) :
    HEq ((e ▸ u).eval M δ ρ) (u.eval M δ ρ) := by cases e; rfl

theorem introduction (xs : Curried.Args δ b.arg) :
    Curried.uncurry δ b.arg b.self ((b.intro f).eval M δ ρ) xs = b.build δ xs := by
  have e := (transport (M := M) δ ρ (Ty.subst_arrows b.fields _ b.args)
    (b.useOp f .ctor)).trans (focusOp b f δ ρ .ctor)
  have u := uncurry b.fields _ b.args δ _ _ e xs _ (fun j =>
    (cast_heq (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args δ)) (xs j)).symm)
  change HEq _ (Curried.uncurry _ _ _ (Curried.curry _ _ _ _) _) at u
  rw [Curried.uncurry_curry] at u
  exact eq_of_heq (u.trans (cast_heq _ _).symm)

private theorem unary {r : Ty m} {ts : Fin k → Ty m} (hk : k = 1) (δ : TyEnv m)
    (make : Curried.Args δ ts → Val δ r) (test : Val δ r → Bool) (sel : Val δ r → Curried.Args δ ts) :
    HEq (Method.eval δ make test sel .make) (Method.eval δ make test sel .ctor) := by
  subst k
  apply heq_of_eq
  funext x
  change make _ = make _
  congr 1
  funext i
  rw [show i = 0 by omega]
  rfl

theorem unary_intro (hk : (b.group.layout b.index b.tag).arity = 1) :
    HEq ((b.useOp f .make).value M δ) ((b.intro f).eval M δ ρ) := by
  let empty : Env δ Fin.elim0 := fun i => i.elim0
  exact (focusOp b f δ empty .make).trans ((unary hk _ _ _ _).trans
    ((transport (M := M) δ ρ (Ty.subst_arrows b.fields _ b.args)
      (b.useOp f .ctor)).trans (focusOp b f δ ρ .ctor)).symm)

theorem selection (x : Term F Γ b.self) (j : b.Slot) :
    (b.get f x j).eval M δ ρ = b.project δ (x.eval M δ ρ) j := by
  have u := app (b.self_carrier δ) (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args δ))
    (focusOp b f δ ρ (.get j)) (cast_heq (b.self_carrier δ) (x.eval M δ ρ)).symm
  exact eq_of_heq (u.trans (cast_heq _ _).symm)

theorem eta (single : ∀ c, c = b.tag) (x : Val δ b.self) :
    b.build δ (b.project δ x) = x := by
  unfold Focus.build Focus.project
  simp only [cast_cast, cast_eq]
  rw [b.law.eta _ _ _ _ single, cast_cast, cast_eq]

theorem payload (hn : (b.group.layout b.index b.tag).arity ≠ 0)
    (x : Val δ b.self) (y : Val δ ((Payload.type b.fields).subst b.args)) :
    x = (b.useOp f .make).value M δ y ↔
      (b.useOp f .test).value M δ x = true ∧ (b.useOp f .select).value M δ x = y := by
  let empty : Env δ Fin.elim0 := fun j => j.elim0
  refine Group.Proofs.transfer (b.self_carrier δ) (congrArg HOL.Pointed.carrier ((Payload.type b.fields).denote_subst b.args δ))
    (focusOp b f δ empty .make) (focusOp b f δ empty .test) (focusOp b f δ empty .select) ?_ x y
  intro u v
  simp only [Method.eval]
  exact (b.law.match_iff b.index b.sizes (b.params δ) b.tag u _).trans
    (and_congr Iff.rfl (Payload.eq_decode _ _ hn _ _))

theorem literal (hz : (b.group.layout b.index b.tag).arity = 0) (x : Val δ b.self) :
    (b.useOp f .test).value M δ x = true ↔ x = (b.useOp f (.literal hz)).value M δ := by
  let empty : Env δ Fin.elim0 := fun j => j.elim0
  refine Group.Proofs.transferZero (b.self_carrier δ) (focusOp b f δ empty (.literal hz)) (focusOp b f δ empty .test) ?_ x
  intro u
  simp only [Method.eval]
  refine Iff.trans ?_ (b.law.match_iff b.index b.sizes (b.params δ) b.tag u _).symm
  exact ⟨fun ht => ⟨ht, funext fun j => (j.cast hz).elim0⟩, And.left⟩

end Silmaril.Logic.Lem.Datatype.Adapter.Branch.Proofs
