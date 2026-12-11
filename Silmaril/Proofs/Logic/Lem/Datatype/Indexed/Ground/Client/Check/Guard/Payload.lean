module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Payload

/-! # Transport each field before forming a pattern payload -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard.Proofs
open Core Adapter

private theorem apply_heq {A B C D : Type} {f : A → B} {g : C → D} {x : A} {y : C}
    (o : B = D) (e : HEq f g) (h : HEq x y) : HEq (f x) (g y) := by cases o; exact heq_of_eq (congr_heq e h)

private theorem prod_heq {A B C D : Type} {a : A} {b : B} {c : C} {d : D}
    (x : HEq a c) (y : HEq b d) : HEq (a, b) (c, d) := by cases x; cases y; rfl

variable {D : TypeModel} {n t : Nat} (δ : TyEnv n) (η : TyEnv t)

private theorem encode_heq : {m : Nat} → (a : Fin m → Ty n) → (b : Fin m → Ty t) →
    (xs : Curried.Args δ a) → (ys : Curried.Args η b) → (∀ i, HEq (xs i) (ys i)) →
    HEq (Payload.encode δ a xs) (Payload.encode η b ys)
  | 0, _, _, _, _, _ => HEq.rfl
  | 1, _, _, _, _, eq => eq 0
  | _+2, a, b, xs, ys, eq => prod_heq (eq 0)
      (encode_heq (fun i => a i.succ) (fun i => b i.succ) (fun i => xs i.succ) (fun i => ys i.succ) (fun i => eq i.succ))

variable {F : Fragment} {M : @Model D F} (b : Focus D 0) (f : Includes M b)
  {d} {Γ : Ctx 0 d} (ρ : Env Fin.elim0 Γ)

theorem select_eval (x : Value D b.self) :
    run M ((selectorRef b f).term (selector_type b f)) ρ x =
      Payload.encode Fin.elim0 b.arg (b.project Fin.elim0 x) := by
  let δ := b.params Fin.elim0
  let op := b.law.symbol b.index b.sizes b.tag .select
  have eq := (congrFun (congrFun (congrFun f.agrees _) op) δ).trans
    (b.law.eval _ _ _ _ .select)
  have e := ((selectorRef b f).eval_term (selector_type b f) M Fin.elim0 ρ).trans (heq_of_eq eq)
  have o := (Payload.type b.fields).denote_subst b.args Fin.elim0
  rw [payload_subst] at o
  have hx := apply_heq (congrArg HOL.Pointed.carrier o) e (cast_heq (b.self_carrier Fin.elim0) x).symm
  exact eq_of_heq (hx.trans (encode_heq δ Fin.elim0 _ _ _ _ fun _ => (cast_heq _ _).symm))

theorem encode_back {J : TypeModel} : {m : Nat} → (a : Fin m → Types D J) → (ys : ∀ i, Value J (a i).dst) →
    (Types.payload a).back (@Payload.encode _ J Fin.elim0 _ _ ys) =
      @Payload.encode _ D Fin.elim0 _ _ (fun j => (a j).back (ys j))
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _+2, a, ys => congrArg (Prod.mk ((a 0).back (ys 0))) (encode_back (fun j => a j.succ) (fun j => ys j.succ))

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard.Proofs
