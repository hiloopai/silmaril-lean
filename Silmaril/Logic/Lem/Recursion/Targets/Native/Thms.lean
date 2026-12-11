module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Choice
import Silmaril.Proofs.Logic.Lem.Recursion.Targets.Native.Transfer

/-! # Independent model criteria for recursive definitions -/

public section
namespace Silmaril.Logic.Lem.Recursion.Native
open Core
variable {F : Fragment} {n : Nat} {a : Ty n} {D : TypeModel}
  {s : Term F Fin.elim0 (.arr a a)} {M : Model F}

/-- A verified implementation of the unfolding operator suffices,
including a body emitted by the ground occurrence compiler. -/
theorem hol4_fixed_iff {O : HOL4.TypeOps} {S : HOL4.Signature O} {A : HOL4.Ty O 0}
    {N : HOL4.Model S} {δ : TyEnv n} {v : Val δ a} (unique : Determines s M δ v)
    (u : HOL4.Term S [] (.arr A A)) (carrier : HOL4.Value N.families A = Val δ a)
    (step : HEq (u.closed N) (s.value M δ)) (x : HOL4.Term S [] A) :
    (HOL4.room S).Sat (.mk N) (.eq x (.app u x)) ↔ HEq (x.closed N) v :=
  Proofs.hol4_fixed_iff unique u carrier step x

open HOL4.FromLem in
/-- Only instances used by the unfolding operator have to agree. -/
theorem hol4_iff {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    {N : HOL4.Model S} (std : Standard B N.families) {σ : Fin n → HOL4.Ty O 0}
    {g : Globals B F S n} (imports : OnUses (Globals.AgreesAt g M N σ) s)
    {v : Val (params N.families σ) a} (unique : Determines s M (params N.families σ) v)
    (x : HOL4.Term S [] ((ty B a).subst σ)) :
    (HOL4.room S).Sat (.mk N) (hol4Equation g σ s x) ↔ HEq (x.closed N) v :=
  Proofs.hol4_iff std imports unique x

/-- Also applies to the ground occurrence compiler, which needs no
scheme coverage for phantom type variables. -/
theorem hol4_witness {O : HOL4.TypeOps} {S : HOL4.Signature O} {A : HOL4.Ty O 0}
    {N : HOL4.Model S} {δ : TyEnv n} {v : Val δ a} (unique : Determines s M δ v)
    (u : HOL4.Term S [] (.arr A A)) (carrier : HOL4.Value N.families A = Val δ a)
    (step : HEq (u.closed N) (s.value M δ)) :
    HEq ((hol4Select u).closed N) v :=
  Proofs.hol4_witness unique u carrier step

open HOL4.FromLem in
theorem hol4_select {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}
    {N : HOL4.Model S} (std : Standard B N.families) {σ : Fin n → HOL4.Ty O 0}
    {g : Globals B F S n} (imports : OnUses (Globals.AgreesAt g M N σ) s)
    {v : Val (params N.families σ) a} (unique : Determines s M (params N.families σ) v) :
    let x := hol4Select ((translateWith g s (Δ := []) fun i => i.elim0).subst σ)
    (HOL4.room S).Sat (.mk N) (hol4Equation g σ s x) ∧ HEq (x.closed N) v :=
  Proofs.hol4_select std imports unique

universe w
variable {l : ToHOL.Layout n} {b : ToHOL.Binding F l} {δ : TyEnv n} {N : HOLLight.Model.{w} l.sig}
  {u : HOLLight.Tm} (e : ToHOL.Represents b 0 s u) (h : ToHOL.Fits l.types Fin.elim0 [])
  (R : ToHOL.Representation b M δ N) {v : Val δ a}

/-- Pointwise representation, including the candidate's entire function
type. The target can use different carriers and a larger universe. -/
theorem hol_iff (unique : Determines s M δ v) (x : HOLLight.Checked l.sig [] (ToHOL.ty l.types a)) :
    (Institution.Metatheory.HOL.room l.sign).Sat (.mk N) (equation e h x) ↔
      ∀ ρ ν, x.denote N ρ ν .empty = R.encode ρ (ToHOL.covers_arr.mp (e.covers h.covers)).1 v :=
  Proofs.hol_iff e h R unique x

/-- The corresponding Pure judgment in any model of the HOL schemas.
A derivation is sufficient wherever its additional hypotheses hold. -/
theorem isabelle_iff (A : ((Isabelle.rooms.{w} Isabelle.HOL.axioms).obj l.sign).Mod)
    (E : ToHOL.Representation b M δ A.obj.as.object) (unique : Determines s M δ v)
    (x : HOLLight.Checked l.sig [] (ToHOL.ty l.types a)) :
    Isabelle.Pure.Valid A.obj.as (Isabelle.HOL.translate (equation e h x)) ↔
      ∀ ρ ν, x.denote A.obj.as.object ρ ν .empty = E.encode ρ (ToHOL.covers_arr.mp (e.covers h.covers)).1 v :=
  ((Isabelle.HOL.sequentCorridor _).sat A _).trans (hol_iff e h E unique x)

theorem hol_select (unique : Determines s M δ v) :
    let x := select (e.checked (Δ := []) h)
    (Institution.Metatheory.HOL.room l.sign).Sat (.mk N) (equation e h x) ∧
      ∀ ρ ν, x.denote N ρ ν .empty = R.encode ρ (ToHOL.covers_arr.mp (e.covers h.covers)).1 v :=
  Proofs.hol_select e h R unique

theorem isabelle_select (A : ((Isabelle.rooms.{w} Isabelle.HOL.axioms).obj l.sign).Mod)
    (E : ToHOL.Representation b M δ A.obj.as.object) (unique : Determines s M δ v) :
    Isabelle.Pure.Valid A.obj.as (Isabelle.HOL.translate (equation e h (select (e.checked (Δ := []) h)))) :=
  ((Isabelle.HOL.sequentCorridor _).sat A _).mpr (hol_select e h E unique).1

end Silmaril.Logic.Lem.Recursion.Native
