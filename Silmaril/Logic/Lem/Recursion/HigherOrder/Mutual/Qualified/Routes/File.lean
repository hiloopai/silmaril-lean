module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes.Thms
public import Silmaril.Logic.Lem.Shallow.Checkpoint.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A complete typed file with its original class, reservations and mutual group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
open Core
open scoped Shallow

variable (isa : Bool)

def schedule := (jobs isa).dropLast ++ [Elaboration.Job.install (scope isa) decl pub]

theorem issued : jobs isa = schedule isa := by cases isa <;> lem_rfl

def code : Elaboration.Code (start isa) (schedule isa) (installation isa).world :=
  Shallow.Checkpoint.joinCode (prelude isa).val.2
    (.install (installation isa).checked (by cases isa <;> lem_rfl) (.done _))

def typed : Elaboration.TypedFile (target isa) [] (start isa) file (installation isa).world :=
  ⟨"Routes", by lem_rfl, rfl, by decide +kernel, (layout isa).val.val.1, schedule isa,
    (issued isa) ▸ (layout isa).val.property, code isa, fun h => (h (by cases isa <;> lem_rfl)).elim⟩

def development : Elaboration.DevelopmentWith (policy isa) .unit source.val :=
  ⟨_, .refl _, _, _, .cons (typed isa) (.nil _ _)⟩

theorem targets : letI := (previous isa).types
    ClosedTargets (orders.sides (origin isa).bodies) (development isa).world.runtime :=
  (origin isa).installed (cls isa) (implementation isa) (on isa)

theorem key (i : Fin 2) : (scope isa).key (xs.get i) = ["Routes", xs.get i] := by cases isa <;> lem_rfl

def exported (i : Fin 2) : Shallow.Value (development isa) ["Routes", xs.get i] (orders.spec i).lower :=
  ⟨["Routes", xs.get i], .child (m := (typed isa).finalScope.exports) rfl (by cases isa <;> lem_rfl)
    (.value (by revert i; refine Fin.forall_fin_two.mpr ?_; constructor <;> cases isa <;> lem_rfl)),
    .inr (.fn i), by rw [← key isa i]; exact (origin isa).lookup (cls isa) (implementation isa) (on isa) i⟩

/-- Recover the solved function in common coordinates from the
installed, publicly named scheme. -/
theorem result_at (i : Fin 2) :
    (orders.align i).families (exported isa i).apply = fun δ => env (@answer .unit δ) i := by
  have h : (exported isa i).apply = (orders.align i).families.symm (fun δ => env (@answer .unit δ) i) := by
    cases isa <;> lem_rfl
  rw [h]; exact (orders.align i).families.apply_symm_apply _

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes
