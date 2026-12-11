module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Choice

public section
namespace Silmaril.Logic.Lem.Recursion.Native.Proofs
open Core
variable {F : Fragment} {n : Nat} {a : Ty n} {D : TypeModel}
  {s : Term F Fin.elim0 (.arr a a)} {M : Model F}

private theorem transport {α β : Type} (h : α = β) (u : α → α) (w : β → β)
    (eq : HEq u w) {v : β} (unique : ∀ x, x = w x ↔ x = v) (x : α) :
    x = u x ↔ HEq x v := by
  subst β
  rw [eq_of_heq eq, unique, heq_iff_eq]

theorem hol4_fixed_iff {O : HOL4.TypeOps} {S : HOL4.Signature O} {A : HOL4.Ty O 0}
    {N : HOL4.Model S} {δ : TyEnv n} {v : Val δ a} (unique : Determines s M δ v)
    (u : HOL4.Term S [] (.arr A A)) (carrier : HOL4.Value N.families A = Val δ a)
    (step : HEq (u.closed N) (s.value M δ)) (x : HOL4.Term S [] A) :
    (HOL4.room S).Sat (.mk N) (.eq x (.app u x)) ↔ HEq (x.closed N) v :=
  (HOL4.Term.denote_eq_iff _ _ _ _).trans (transport carrier _ _ step unique _)

open HOL4.FromLem in
theorem hol4_iff {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    {N : HOL4.Model S} (std : Standard B N.families) {σ : Fin n → HOL4.Ty O 0}
    {g : Globals B F S n} (imports : OnUses (Globals.AgreesAt g M N σ) s)
    {v : Val (params N.families σ) a} (unique : Determines s M (params N.families σ) v)
    (x : HOL4.Term S [] ((ty B a).subst σ)) :
    (HOL4.room S).Sat (.mk N) (hol4Equation g σ s x) ↔ HEq (x.closed N) v := by
  refine hol4_fixed_iff unique _ (value_ty std σ a) ?_ x
  exact eval_with std σ s imports _ _ _ (fun i => i.elim0)

private theorem hol4_fixed {O : HOL4.TypeOps} {S : HOL4.Signature O} {A : HOL4.Ty O 0}
    (u : HOL4.Term S [] (.arr A A)) (N : HOL4.Model S)
    (ex : ∃ x, x = u.closed N x) :
    (hol4Select u).closed N = u.closed N ((hol4Select u).closed N) := by
  classical
  let _ := N.families.toHOL
  let P (x : HOL4.Value N.families A) := decide (x = u.closed N x)
  obtain ⟨x, hx⟩ := ex
  exact of_decide_eq_true (HOL.chooseValue_spec (A := A.lower) P x (decide_eq_true hx))

private theorem transport_exists {α β : Type} (h : α = β) (u : α → α) (f : β → β)
    (he : HEq u f) {v : β} (hv : v = f v) : ∃ x, x = u x := by
  subst β
  rw [eq_of_heq he]
  exact ⟨v, hv⟩

/-- Also applies to the ground occurrence compiler, which needs no
scheme coverage for phantom type variables. -/
theorem hol4_witness {O : HOL4.TypeOps} {S : HOL4.Signature O} {A : HOL4.Ty O 0}
    {N : HOL4.Model S} {δ : TyEnv n} {v : Val δ a} (unique : Determines s M δ v)
    (u : HOL4.Term S [] (.arr A A)) (carrier : HOL4.Value N.families A = Val δ a)
    (step : HEq (u.closed N) (s.value M δ)) :
    HEq ((hol4Select u).closed N) v :=
  (transport carrier _ _ step unique _).mp
    (hol4_fixed u N (transport_exists carrier _ _ step ((unique v).mpr rfl)))

open HOL4.FromLem in
theorem hol4_select {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    {N : HOL4.Model S} (std : Standard B N.families) {σ : Fin n → HOL4.Ty O 0}
    {g : Globals B F S n} (imports : OnUses (Globals.AgreesAt g M N σ) s)
    {v : Val (params N.families σ) a} (unique : Determines s M (params N.families σ) v) :
    let x := hol4Select ((translateWith g s (Δ := []) fun i => i.elim0).subst σ)
    (HOL4.room S).Sat (.mk N) (hol4Equation g σ s x) ∧ HEq (x.closed N) v := by
  intro x
  have value : HEq (x.closed N) v :=
    hol4_witness unique _ (value_ty std σ a) (eval_with std σ s imports _ _ _ (fun i => i.elim0))
  exact ⟨(hol4_iff std imports unique x).mpr value, value⟩

universe w
open HOLLight in
private theorem pick {S : Signature} {A : HOLLight.Ty} (u : Checked S [] (.arr A A))
    (N : HOLLight.Model.{w} S) (ρ : TypeValuation.{w}) (ν : FreeEnv N ρ)
    (x : Value N ρ A) (hx : x = u.denote N ρ ν .empty x) :
    Holds N ρ ν (.equal A (select u).term (.app u.term (select u).term)) := by
  let wf := u.typing.wf
  let f := Shallow.Quote.bvar.{w} (Γ := [A, .arr A A]) 1 rfl wf
  let y := Shallow.Quote.bvar.{w} (Γ := [A, .arr A A]) 0 rfl wf.1
  let c := (Shallow.Quote.lam wf ((Shallow.Quote.lam wf.1 (y.equal (f.app y))).select)).app (.ofChecked u)
  let p (z : Value N ρ A) := Carrier.eq _ z (u.denote N ρ ν .empty z)
  have ev : Eval N ρ ν .empty (select u).term A (Carrier.choose _ p) := c.eval N ρ ν .empty
  exact Holds.equal ev (.app (u.eval_denote N ρ ν .empty) ev) ((Carrier.truth_eq _ _).mp
    (Carrier.choose_spec p ((Carrier.truth_eq _ _).mpr hx)))

variable {l : ToHOL.Layout n} {b : ToHOL.Binding F l} {δ : TyEnv n} {N : HOLLight.Model.{w} l.sig}
  {u : HOLLight.Tm} (e : ToHOL.Represents b 0 s u) (h : ToHOL.Fits l.types Fin.elim0 [])
  (R : ToHOL.Representation b M δ N) {v : Val δ a}

theorem hol_iff (unique : Determines s M δ v) (x : HOLLight.Checked l.sig [] (ToHOL.ty l.types a)) :
    (Institution.Metatheory.HOL.room l.sign).Sat (.mk N) (equation e h x) ↔
      ∀ ρ ν, x.denote N ρ ν .empty = R.encode ρ (ToHOL.covers_arr.mp (e.covers h.covers)).1 v := by
  have atEnv (ρ : HOLLight.TypeValuation.{w}) (ν : HOLLight.FreeEnv N ρ) :
      HOLLight.Holds N ρ ν (.equal (ToHOL.ty l.types a) x.term (.app u x.term)) ↔
        x.denote N ρ ν .empty = R.encode ρ (ToHOL.covers_arr.mp (e.covers h.covers)).1 v := by
    let E := R.encode ρ (ToHOL.covers_arr.mp (e.covers h.covers)).1
    let y := E.symm (x.denote N ρ ν .empty)
    have hy : E y = x.denote N ρ ν .empty := E.apply_symm_apply _
    have hx : HOLLight.Eval N ρ ν .empty x.term _ (E y) := hy.symm ▸ x.eval_denote _ _ _ _
    have env : R.pull ρ h ν .empty = (fun i => i.elim0) := funext fun i => i.elim0
    have hu := (R.eval_iff (Δ := []) ρ e h ν .empty _).mpr rfl
    rw [env] at hu
    have hv : HOLLight.Eval N ρ ν .empty (.app u x.term) _ (E (s.value M δ y)) :=
      R.app ρ (e.covers h.covers) _ y ▸ HOLLight.Eval.app hu hx
    rw [HOLLight.Holds.equal_iff, ← hy]
    change _ ↔ E y = E v
    rw [Equiv.apply_eq_iff_eq, ← unique y]
    exact ⟨fun ⟨_, h₁, h₂⟩ => E.injective ((hx.unique h₁).trans (h₂.unique hv)),
      fun eq => ⟨_, hx, (congrArg E eq).symm ▸ hv⟩⟩
  exact ⟨fun hs ρ ν => (atEnv ρ ν).mp (hs ρ ν (by simp [HOLLight.HypsTrue, equation,
    Institution.Metatheory.HOL.Seq.closed])), fun hs ρ ν _ => (atEnv ρ ν).mpr (hs ρ ν)⟩

theorem hol_select (unique : Determines s M δ v) :
    let x := select (e.checked (Δ := []) h)
    (Institution.Metatheory.HOL.room l.sign).Sat (.mk N) (equation e h x) ∧
      ∀ ρ ν, x.denote N ρ ν .empty = R.encode ρ (ToHOL.covers_arr.mp (e.covers h.covers)).1 v := by
  intro x
  have eq : (Institution.Metatheory.HOL.room l.sign).Sat (.mk N) (equation e h x) := by
    intro ρ ν _
    apply pick (e.checked (Δ := []) h) _ _ _ (R.encode ρ (ToHOL.covers_arr.mp (e.covers h.covers)).1 v)
    have env : R.pull ρ h ν .empty = (fun i => i.elim0) := funext fun i => i.elim0
    erw [R.denote (Δ := []) ρ e h ν .empty, env, R.app]
    exact congrArg _ ((unique _).mpr rfl)
  exact ⟨eq, (hol_iff e h R unique x).mp eq⟩

end Silmaril.Logic.Lem.Recursion.Native.Proofs
