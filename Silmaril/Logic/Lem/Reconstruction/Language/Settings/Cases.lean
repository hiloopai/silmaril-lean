module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Families

/-! # Lowering a case after choosing an admissible specialization and dictionaries -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Families
open Core Elaboration
open Directives.Family (Layout)

variable {g : Store} {F : Fragment} {D : TypeModel} {k : Key} {n b : Nat}
  (f : Hom g.frag F) (h : Hom (Qualified.fragment g) F) (M : @Model D F) (δ : TyEnv n)

def Operation.Dictionaries (F : Fragment) : Operation g k n → Type
  | .plain .. => Unit
  | .qualified u .. => ∀ i, Pattern.Closed F (u.application.needs i).domain

def Operation.read : (u : Operation g k n) → u.Dictionaries F → u.Args (D := D) δ
  | .plain .., _ => ()
  | .qualified .., args => fun i => (args i).value M δ

def Operation.term : (u : Operation g k n) → u.Dictionaries F → Pattern.Closed F u.result
  | .plain r _, _ => .global (r.map f)
  | .qualified u .., args => Term.apps ((u.application.ref.term u.application.layout).map h) args

variable {a : Ty n}

private theorem value_ref (r : Ref F n) (eq : r.type = a) :
    (r.term eq).value M δ = (eq ▸ r.eval M δ : Val δ a) := by cases eq; rfl

theorem Operation.eval (u : Operation g k n) (args : u.Dictionaries F) :
    (u.term f h args).value M δ = u.value (M.reduct f) (M.reduct h) δ (u.read M δ args) := by
  cases u with
  | plain => rfl
  | qualified u _ _ => exact (Term.eval_apps ..).trans (congrArg (fun v => Curried.uncurry δ _ _ v _)
      ((Term.eval_map ..).trans (value_ref (M.reduct h) δ _ u.application.layout)))

def Case.term {l : Layout n b} (u : Case g k l a) (args : u.op.Dictionaries F) :
    Pattern.Closed F (l.caseType a) := u.typed ▸ u.op.term f h args

private theorem value_cast {a b : Ty n} (eq : a = b) (u : Pattern.Closed F a) :
    (eq ▸ u : Pattern.Closed F b).value M δ = (eq ▸ u.value M δ : Val δ b) := by cases eq; rfl

theorem Case.eval {l : Layout n b} (u : Case g k l a) (args : u.op.Dictionaries F) :
    (u.term f h args).value M δ =
      (u.typed ▸ u.op.value (M.reduct f) (M.reduct h) δ (u.op.read M δ args) : Val δ (l.caseType a)) :=
  (value_cast M δ u.typed _).trans (congrArg (u.typed ▸ ·) (u.op.eval f h M δ args))

variable {ns ex id xs paths elim} (q : Registration g ns ex id xs paths elim)
    (ν : Numeric.Assignment (Numeric.Source.partition xs).sizes.length)
    (σ : Fin (Numeric.Source.partition xs).types.length → Ty n)
    (ds : q.Dicts ν σ (D := D) δ) {p : Surface.Path} (has : elim = some p)

/-- Use the original symbols even when the branches refer to later globals.
Agreement on each constructor and the guarded default is exact. -/
theorem Registration.case_iff {d : Nat} {Γ : Ctx n d}
    (ok : q.Realizes ν σ (M.reduct f) (M.reduct h) δ ds a)
    (args : (q.cases p has ν σ a).op.Dictionaries F) (ρ : Env δ Γ)
    (x : Term F Γ (q.atTypes ν σ).carrier) (bs : ∀ i, Term F Γ ((q.atTypes ν σ).branch a i))
    (alt : Layout.Default ex (Term F Γ a)) (y : Val δ a) :
    ((q.atTypes ν σ).call ((q.cases p has ν σ a).term f h args) x bs alt).eval M δ ρ = y ↔
      (q.atTypes ν σ).Result δ (q.make ν σ (M.reduct f) (M.reduct h) δ ds) (x.eval M δ ρ)
        (fun i => (bs i).eval M δ ρ) (fun off => (alt off).eval M δ ρ) y := by
  erw [Layout.eval_call, Case.eval]
  exact (((q.atTypes ν σ).computes_iff δ _ ok.1 _).mp (ok.2 p has _) ..).symm

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Families
