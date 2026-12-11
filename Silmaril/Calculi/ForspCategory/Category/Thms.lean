module

public import Silmaril.Calculi.ForspCategory.Category.Defs

/-! # Adequacy and the faithful quotient by finite behavior -/

public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp ForspTyped

variable {S D P W : Type}

theorem relation_injective :
    Function.Injective (relation (S := S) (D := D) (P := P) (W := W)) :=
  fun _ _ h => congrArg (fun k st r => (Except.ok st, r) ∈ k.rel) h

variable [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)
variable (f g : Program rules.quote D P)

/-- On live stores the functor gives exactly the terminal core executions. -/
theorem semantics_iff_runs (st : ListStore S D P W) (r : Partial.Outcome S D P W) :
    (Except.ok st, r) ∈ ((semantics rules spec).map f.arrow).rel ↔
      ∃ n, Runs rules spec n (f.start st) (Partial.result r) :=
  denote_iff_runs rules spec f st r

/-- No instruction of the suffix executes after an exceptional return. -/
theorem semantics_error (e : Fault S) (st : ListStore S D P W) (r : Partial.Outcome S D P W) :
    (Except.error (e, st), r) ∈ ((semantics rules spec).map f.arrow).rel ↔
      r = .error (e, st) := Iff.rfl

theorem project_eq_iff :
    (project rules spec).map f.arrow = (project rules spec).map g.arrow ↔
      denote rules spec f = denote rules spec g := by
  rw [project, CategoryTheory.Quotient.functor_map_eq_iff]
  exact relation_injective.eq_iff

theorem quotientSemantics_factors :
    project rules spec ⋙ quotientSemantics rules spec = semantics rules spec :=
  CategoryTheory.Quotient.lift_spec ..

instance : (quotientSemantics rules spec).Faithful := by
  unfold quotientSemantics
  infer_instance

end Silmaril.Calculi.ForspCategory
