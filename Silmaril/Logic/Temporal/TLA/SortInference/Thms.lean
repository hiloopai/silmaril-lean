module

public import Silmaril.Logic.Temporal.TLA.SortInference.Defs
public import Silmaril.Logic.Temporal.TLA.SortConstraints.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.SortInference

/-! # Generated constraints against the sort judgment

For every assignment that covers an expression's parameters, the constraints
`generate` emits hold exactly when the expression has a sort, and the sort term it
returns names that sort. When generation stops, the expression has no sort.
-/

public section

namespace Silmaril.Logic.Temporal.TLA.SortInference

open SortConstraints (Constraint admissible assignments)

variable {α : Type}

/-- An expression has at most one sort under an assignment. -/
theorem hasSort_unique {assignment : List α} {e : Expr α} {x y : α}
    (hx : HasSort assignment e x) (hy : HasSort assignment e y) : x = y :=
  Proofs.Logic.Temporal.TLA.SortInference.hasSort_unique hx hy

variable [DecidableEq α]

/-- Generation after earlier constraints `s` prepends its own constraints `new`.
They are preserved by every sort of `e`, and reflect one when `e`'s parameters
are in range. The elaborator relies on this form: it generates several
positions into one list. -/
theorem generate_run_ok {e : Expr α} {s s' : List (Constraint α)} {t : SortTerm α}
    (h : (generate e).run s = .ok (t, s')) :
    ∃ new, s' = new ++ s ∧ ∀ assignment,
      (∀ x, HasSort assignment e x → (∀ c ∈ new, c.Holds assignment) ∧ t.eval assignment = some x) ∧
      (e.Scoped assignment.length → (∀ c ∈ new, c.Holds assignment) →
        ∃ x, t.eval assignment = some x ∧ HasSort assignment e x) :=
  Proofs.Logic.Temporal.TLA.SortInference.generate_ok h

/-- Generation stops only on expressions with no sort under any assignment. -/
theorem generate_run_error {e : Expr α} {s : List (Constraint α)} {r : Stop}
    (h : (generate e).run s = .error r) (assignment : List α) (x : α) : ¬ HasSort assignment e x :=
  Proofs.Logic.Temporal.TLA.SortInference.generate_error h assignment x

variable {e : Expr α} {t : SortTerm α} {cs : List (Constraint α)} {assignment : List α}

/-- Preservation: a sort of `e` satisfies its constraints and is named by its term. -/
theorem constraints_preserve (h : constraints e = .ok (t, cs)) {x : α}
    (hx : HasSort assignment e x) : (∀ c ∈ cs, c.Holds assignment) ∧ t.eval assignment = some x :=
  Proofs.Logic.Temporal.TLA.SortInference.constraints_preserve h hx

/-- Reflection: an in-range assignment satisfying the constraints sorts `e`. -/
theorem constraints_reflect (h : constraints e = .ok (t, cs)) (hscoped : e.Scoped assignment.length)
    (hcs : ∀ c ∈ cs, c.Holds assignment) : ∃ x, t.eval assignment = some x ∧ HasSort assignment e x :=
  Proofs.Logic.Temporal.TLA.SortInference.constraints_reflect h hscoped hcs

/-- A stop means `e` has no sort. -/
theorem constraints_error {r : Stop} (h : constraints e = .error r) {x : α} :
    ¬ HasSort assignment e x :=
  Proofs.Logic.Temporal.TLA.SortInference.constraints_error h

/-- The constraints' admissible assignments are exactly the enumerated assignments
under which `e` has a sort. -/
theorem mem_admissible_constraints {all : List α} {n : Nat} (h : constraints e = .ok (t, cs))
    (hscoped : e.Scoped n) :
    assignment ∈ admissible all n cs ↔ assignment ∈ assignments all n ∧ ∃ x, HasSort assignment e x :=
  Proofs.Logic.Temporal.TLA.SortInference.mem_admissible_constraints h hscoped

/-- `solveExpr` returns only assignments under which `e` has a sort. -/
theorem solveExpr_sound {all : List α} {n : Nat} (h : solveExpr all n e = some assignment)
    (hscoped : e.Scoped n) : assignment ∈ assignments all n ∧ ∃ x, HasSort assignment e x :=
  Proofs.Logic.Temporal.TLA.SortInference.solveExpr_sound h hscoped

/-- `solveExpr` finds an assignment whenever one sorts `e`. -/
theorem solveExpr_complete {all : List α} {n : Nat} {x : α}
    (hmem : assignment ∈ assignments all n) (hx : HasSort assignment e x) :
    (solveExpr all n e).isSome :=
  Proofs.Logic.Temporal.TLA.SortInference.solveExpr_complete hmem hx

end Silmaril.Logic.Temporal.TLA.SortInference
