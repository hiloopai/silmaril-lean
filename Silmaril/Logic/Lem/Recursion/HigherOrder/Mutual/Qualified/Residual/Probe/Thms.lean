module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The original unequal exports and the missing constraint in the changed group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe
open Core Indreln.Binders
open Example (cls start policy)
open scoped Shallow
variable (isa : Bool) {T : TypeModel}

/-- Even though the changed wide no longer calls narrow, Lem requires
both signatures to cover the residuals of the entire group. -/
theorem missing :
    let z := (rows isa true).val
    ¬ (∀ i, ∃ u, Classes.Translates (previous isa true).data z.entries (outer (ctx sig) (domains live))
      (inside ps xs sig live) (z.original i) u) := by
  dsimp only
  erw [(rows isa true).val.minimal live]
  exact fun h => (by decide +kernel : B ∉ live) (h ((mem_union _ _).mpr ⟨0, by rw [(collected isa true).1]; simp⟩))

theorem no_origin (qs : Needs 2) :
    ¬ ∃ a : Origin (previous isa true) (scope isa true) (info isa true) ps xs sig qs order schemes,
      a.toRows = (rows isa true).val := by
  rintro ⟨a, eq⟩
  apply missing isa
  exact ((rows isa true).val.minimal live).mpr (by rw [← eq, a.inferred]; exact a.cover 1)

theorem unambiguous (bad : Bool) (i : Fin 2) :
    Inference.Unambiguous (ctx sig) (Inference.forget ((rows isa bad).val.original i).erase) (ctx sig i) := by
  apply ((Inference.check_isSome_iff _ _ _).mp ?_).2
  revert i; refine two ?_ ?_ <;> cases isa <;> cases bad <;> lem_rfl

/-- Even allowing fresh inference of all global type arguments and
lambda domains at these monotypes cannot avoid the missing key. -/
theorem no_elaboration :
    let z := (rows isa true).val
    ¬ (∀ i, ∃ t : Term (Classes.source (previous isa true).frag) (ctx sig) (ctx sig i), ∃ u,
      Inference.forget t.erase = Inference.forget (z.original i).erase ∧
      Classes.Translates (previous isa true).data z.entries (outer (ctx sig) (domains live)) (inside ps xs sig live) t u) :=
  fun h => missing isa (((rows isa true).val.minimal live).mpr
    (((rows isa true).val.inference_iff live (unambiguous isa true)).mp h))

section
variable (M : @Model T (previous isa false).frag) (δ : TyEnv 2) (hd : M.reduct (previous isa false).data = Data.model)

include hd in
theorem step_eq : step (origin isa).bodies M δ = unfoldOnce δ := Proofs.step_eq isa M δ hd

def solution : Solution (origin isa).bodies M δ :=
  ⟨answer δ, fun f => by rw [step_eq isa M δ hd]; exact Proofs.unique δ f⟩

end

theorem projects : (origin isa).Projects (members.model (@answer T)) candidate := Proofs.projects isa

def exported : Exported (origin isa) (members.model (@answer T)) :=
  ⟨candidate, ((origin isa).projects_iff _ _).mp (projects isa)⟩

theorem generic_data : (@Elaboration.World.model (previous isa false) T).reduct (previous isa false).data =
    Data.model := by cases isa <;> lem_rfl

def program : Program (origin isa) where
  impl.runtime := fun δ => solution isa _ δ ((previous isa false).dataLaw (by rw [on]; rfl))
  impl.generic := fun [_] δ => solution isa _ δ (generic_data isa)
  runtime := exported isa
  generic := fun [_] => exported isa

def pub : Elaboration.Publication := { values := xs }

def installation : Elaboration.Installation (previous isa false) (scope isa false) (decl false) pub :=
  let sub := Elaboration.Component.right (a := Classes.Adapter.rules (Example.target isa))
    (b := rules (Example.target isa)) (D := .unit) rfl
  (origin isa).install (cls isa) sub.rules (on isa false) (program isa) (clauses isa) (by cases isa <;> lem_rfl)

def schedule := (jobs isa false).dropLast ++ [Elaboration.Job.install (scope isa false) (decl false) pub]

theorem issued : jobs isa false = schedule isa := by cases isa <;> lem_rfl

def code : Elaboration.Code (start isa) (schedule isa) (installation isa).world :=
  Shallow.Checkpoint.joinCode (prelude isa false).val.2
    (.install (installation isa).checked (by cases isa <;> lem_rfl) (.done _))

def typed : Elaboration.TypedFile (Example.target isa) [] (start isa) (file false) (installation isa).world :=
  ⟨"Probe", by lem_rfl, rfl, by decide +kernel, (layout isa false).val.val.1,
    schedule isa, (issued isa) ▸ (layout isa false).val.property, code isa, fun h => (h (by cases isa <;> lem_rfl)).elim⟩

def development : Elaboration.DevelopmentWith (policy isa) .unit source.val :=
  ⟨_, .refl _, _, _, .cons (typed isa) (.nil _ _)⟩

theorem realized : letI := (previous isa false).types
    (origin isa).Realized (development isa).world.runtime :=
  (origin isa).installed (cls isa) (program isa) (on isa false)

theorem original : let v := previous isa false
    letI := v.types
    (origin isa).relation ⟨v.types, v.runtime⟩ ((development isa).world.runtime.reduct Hom.right) :=
  (origin isa).installed_source (cls isa) (program isa) (on isa false)

theorem key (i : Fin 2) : (scope isa false).key (xs.get i) = ["Probe", xs.get i] := by cases isa <;> lem_rfl

def named (i : Fin 2) : Shallow.Value (development isa) ["Probe", xs.get i] (schemes.spec i).lower :=
  ⟨["Probe", xs.get i], .child (m := (typed isa).finalScope.exports) rfl (by cases isa <;> lem_rfl)
    (.value (by revert i; refine two ?_ ?_ <;> cases isa <;> lem_rfl)),
    .inr (schemes.lowered.symbol i), by rw [← key isa i]; exact (origin isa).lookup (cls isa) (program isa) (on isa false) i⟩

theorem at_export (i : Fin 2) : (named isa i).apply = @values .unit i := by cases isa <;> lem_rfl

/-- The public equations printed for this particular file supply only
dictionaries bound on the left. The two functions quantify different
parameters. In particular the narrow call takes the *second* dictionary. -/
theorem public_equations (δ : TyEnv 2) (db : @Val _ .unit δ B.goal.dict) (da : @Val _ .unit δ A.goal.dict)
    (b : Bool) (x : (δ 0).carrier) (y : (δ 1).carrier) :
    let wide := (named isa 0).apply (plain.project 0 δ)
    let narrow := (named isa 1).apply (plain.project 1 δ)
    wide db da b x y = (if b then narrow da false x else wide db da true x y) ∧
      narrow da b x = (if b then da.1 x else narrow da true x) := by
  rw [at_export, at_export]
  cases b <;> constructor <;> rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe
