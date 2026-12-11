module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Operations
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Library
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Transport

/-! # The two Core evaluations of a constructor and a guarded case -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
open Core Adapter
section
variable {D : TypeModel} {K : Fragment} {M : @Model D K} {d : Nat} {Γ : Ctx 0 d}

private theorem cast_run {s t : Ty 0} (e : s = t) (u v : Term K Γ s) (ρ : Env Fin.elim0 Γ)
    (eq : run M u ρ = run M v ρ) : run M (e ▸ u) ρ = run M (e ▸ v) ρ := by cases e; exact eq

variable {b : Focus D 0} (f : Includes M b) (ρ : Env Fin.elim0 Γ)

include f in
theorem introduction (z : Constructor M b) (ys : Curried.Args Fin.elim0 b.arg) :
    Curried.uncurry Fin.elim0 b.arg b.self (run M (z.term M b) ρ) ys = b.build Fin.elim0 ys := by
  have e : run M (z.term M b) ρ = run M (b.intro f) ρ := by
    apply cast_run
    have u := congrFun (congrFun f.agrees _) (b.law.symbol b.index b.sizes b.tag .ctor)
    exact congrArg (cast _) (congrFun (z.law.trans u.symm) (b.params Fin.elim0))
  rw [e]; exact b.introduction f Fin.elim0 ρ ys

include f in
theorem construct (z : Constructor M b) (xs : ∀ j, Term K Γ (b.arg j)) :
    run M ((z.term M b).apps xs) ρ = b.build Fin.elim0 (fun j => run M (xs j) ρ) := by
  unfold run; rw [Term.eval_apps]; exact introduction f ρ z _

theorem isTag_eval (x : Term K Γ b.self) : run M (isTag b f x) ρ = tagAt b (run M x ρ) := by
  let s := b.law.symbol b.index b.sizes b.tag .test
  have e := congrFun (congrFun (congrFun f.agrees _) s) (b.params Fin.elim0)
  have q : HEq (run M (b.useOp f .test) ρ) (b.law.test b.index b.sizes (b.params Fin.elim0) b.tag) :=
    (cast_heq _ _).trans (heq_of_eq (e.trans (b.law.eval _ _ _ _ .test)))
  have h := congr_heq q (cast_heq (b.self_carrier Fin.elim0) (run M x ρ)).symm
  exact h

theorem case_eval (L : Sugar.Library M) (x : Term K Γ b.self) (j : b.Slot) {t : Ty 0}
    (yes : Term K Γ (.arr (b.arg j) t)) (no : Term K Γ t) :
    run M (caseAt b f L x j yes no) ρ =
      if tagAt b (run M x ρ) then run M yes ρ (b.project Fin.elim0 (run M x ρ) j) else run M no ρ := by
  have e := isTag_eval f ρ x
  unfold run at e ⊢
  rw [caseAt, Sugar.eval_branch, e, Term.eval, Focus.selection]

end
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L} {D J : TypeModel}
  (same : Agrees H.old J D) (h : L.Realizes D) (r : F.group.Realizes J)
  (k : P.header.Index) (c : F.group.Tag k) {K W : Fragment} {M : @Model D K} {N : @Model J W}
  (f : Includes M (indexed h k c)) (g : Includes N (regular r k c))
  {d : Nat} {Γ : Context D J d}
local notation "A" => indexed h k c
local notation "B" => regular r k c
local notation "T" => object same h r k

include f g in
theorem make (a : Constructor M A) (b : Constructor N B)
    (xs : ∀ j, Program M N Γ (field same h r k c j)) (ρ : @Env _ _ J Fin.elim0 Γ.dst) :
    (T).back (run N ((b.term N B).apps (fun j => (xs j).dst)) ρ) =
      run M ((a.term M A).apps (fun j => (xs j).src)) (Γ.env ρ) := by
  refine (congrArg _ (construct g ρ b _)).trans ((build same h r k c _).trans ?_)
  exact (congrArg ((A).build Fin.elim0) (funext fun j => (xs j).commutes ρ)).trans (construct f _ a _).symm

variable (x : Program M N Γ (object same h r k))

theorem same_tag (ρ : @Env _ _ J Fin.elim0 Γ.dst) :
    tagAt B (run N x.dst ρ) = tagAt A (run M x.src (Γ.env ρ)) :=
  (tag same h r k c _).symm.trans (congrArg _ (x.commutes ρ))

theorem test (ρ : @Env _ _ J Fin.elim0 Γ.dst) :
    run N (isTag B g x.dst) ρ = run M (isTag A f x.src) (Γ.env ρ) :=
  (isTag_eval g ρ _).trans ((same_tag same h r k c x ρ).trans (isTag_eval f _ _).symm)

theorem caseField (l : @Sugar.Library D _ M) (u : @Sugar.Library J _ N) (j : F.group.Slot k c)
    {t : Types D J} (yes : Program M N Γ ((field same h r k c j).arr t)) (no : Program M N Γ t)
    (ρ : @Env _ _ J Fin.elim0 Γ.dst) :
    t.back (run N (caseAt B g u x.dst j yes.dst no.dst) ρ) =
      run M (caseAt A f l x.src j yes.src no.src) (Γ.env ρ) := by
  erw [case_eval, case_eval, ← same_tag same h r k c x ρ]
  split
  · rename_i hit
    have eq := (project same h r k c _ j hit).trans
      (congrArg (fun y => (A).project Fin.elim0 y j) (x.commutes ρ))
    exact (yes.call ρ _).trans (congrArg _ eq)
  · exact no.commutes ρ

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
