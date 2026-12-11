module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A typed development of the unchanged two-definition file -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
open Core
open scoped Shallow

def pub : Elaboration.Publication := {values := ["flip"]}
def decl := (file false).decls[1]'(by decide)

def jobs (t : Surface.Target) : List Elaboration.Job :=
  [.definition ["Flip", "apply"] (before t false).visible none rhs, .install (scope t false) decl pub]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
variable (isa : Bool)

def layout := Shallow.success
  (Elaboration.layoutWith (fun _ _ d => match d.val with
      | .value (.recursive ..) => some (.ok pub)
      | _ => none) (target isa) (Elaboration.origin (file false)) 32 (before (target isa) false) (file false).decls)
  (by cases isa <;> lem_rfl)

theorem issued : (layout isa).val.val.2 = jobs (target isa) := by cases isa <;> lem_rfl

def installation : Elaboration.Installation (previous (target isa)) (scope (target isa) false) decl pub :=
  (origin (target isa) false).install (program (target isa)) (ts := .all) rfl (by lem_rfl) (by cases isa <;> lem_rfl)

theorem admitted (t : Surface.Target) : Elaboration.Admitted (start t) (before t false).visible rhs.val
    none sig (applyTerm t) :=
  Eq.mp (congrArg (fun a => Elaboration.Admitted (start t) (before t false).visible rhs.val none a.1 a.2)
    (inferred t false)) (checkedApply t false).val.agrees

def code : Elaboration.Code (start (target isa)) (jobs (target isa)) (installation isa).world :=
  let t := target isa
  let u := applyTree t false
  .defn sig ⟨applyTerm t, u.property ▸ u.val.ordinary_lowers⟩ (admitted t) ⟨rfl, rfl⟩
    (.install (installation isa).checked (by cases isa <;> lem_rfl) (.done _))

def typed : Elaboration.TypedFile (target isa) [] (start (target isa)) (file false) (installation isa).world :=
  ⟨"Flip", by lem_rfl, rfl, by decide +kernel, (layout isa).val.val.1, jobs (target isa),
    (issued isa) ▸ (layout isa).val.property, code isa, fun bad => (bad rfl).elim⟩

def development : Elaboration.DevelopmentWith (rules (target isa)) .unit decreasing.val :=
  ⟨_, .refl _, _, _, .cons (typed isa) (.nil _ _)⟩

def exported : Shallow.Value (development isa) ["Flip", "flip"] ⟨0, .arr .bool .bool⟩ :=
  ⟨["Flip", "flip"], .child (m := (typed isa).finalScope.exports) rfl (by cases isa <;> lem_rfl)
    (.value (by cases isa <;> lem_rfl)), .inr .fresh, by cases isa <;> lem_rfl⟩

def exportedApply : Shallow.Value (development isa) ["Flip", "apply"] sig.scheme :=
  ⟨["Flip", "apply"], .child (m := (typed isa).finalScope.exports) rfl (by cases isa <;> lem_rfl)
    (.value (by cases isa <;> lem_rfl)), .inl (.inr .fresh), by cases isa <;> lem_rfl⟩

theorem result : (exported isa).apply Fin.elim0 = fun _ => false :=
  evaluates (target isa) (start (target isa)).runtime Fin.elim0 rfl rfl

/-- The original equation with both public names from this development.
Taking the exported flip for f gives unfolding. The converse gives uniqueness. -/
theorem equation_iff (f : Bool → Bool) :
    (∀ b, f b = if b then false else (exportedApply isa).apply (fun _ => ⟨Bool, false⟩) f true) ↔
      f = (exported isa).apply Fin.elim0 := by
  have eq := unique (target isa) (start (target isa)).runtime Fin.elim0 f
  rw [applied] at eq; rw [result]
  exact ⟨fun h => eq.mp (funext h), fun h => congrFun (eq.mpr h)⟩

theorem targets : letI := (previous (target isa)).types
    ClosedTargets (sides (origin (target isa) false).body) (development isa).world.runtime :=
  (origin (target isa) false).installed (program (target isa))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
