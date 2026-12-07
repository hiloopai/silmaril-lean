module

import Silmaril.Logic.Temporal.TLA.SortInference.Thms
import Silmaril.Logic.Temporal.TLA.Kernel.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Kernel checks of `generate` over the two TLA+ scalar sorts, regressions that
use the reflection and preservation laws, and a transitive audit of the axioms
those laws use. -/

namespace Silmaril.Logic.Temporal.TLA.SortInference.Examples

open Kernel (Scalar)
open SortConstraints (admissible assignments)

private def sorts : List Scalar := [.int, .bool]

/-! ## Shared parameters through nested expressions

`IF p0 = (p1 /\ p2 < 0) THEN p3 = p4 /\ p4 + 1 < 0 ELSE p1 = p0`. `p1` is Boolean
as a conjunct and `p0` meets it through the nested equality and again in the
`ELSE` branch. `p4` is an integer through the arithmetic and `p3` meets it only
through `p3 = p4`. -/
private def nested : Expr Scalar :=
  .ite .bool
    (.eq .bool (.param 0) (.binary .bool .bool (.param 1) (.binary .int .bool (.param 2) (.known .int))))
    (.binary .bool .bool (.eq .bool (.param 3) (.param 4))
      (.binary .int .bool (.binary .int .int (.param 4) (.known .int)) (.known .int)))
    (.eq .bool (.param 1) (.param 0))

private theorem nested_constraints : constraints nested = .ok (.known .bool,
    [.same 1 0, .fixed 4 .int, .same 3 4, .fixed 0 .bool, .fixed 1 .bool, .fixed 2 .int]) :=
  rfl

private theorem nested_scoped : nested.Scoped 5 := by simp [nested, Expr.Scoped]

/-- Among all 32 assignments, exactly one sorts `nested`, and the solver finds it. -/
example (assignment : List Scalar) (h : assignment ∈ assignments sorts 5) :
    (∃ x, HasSort assignment nested x) ↔ assignment = [.bool, .bool, .int, .int, .int] := by
  have hadm : admissible sorts 5
      [.same 1 0, .fixed 4 .int, .same 3 4, .fixed 0 .bool, .fixed 1 .bool, .fixed 2 .int] =
      [[.bool, .bool, .int, .int, .int]] := by decide
  have hmem := mem_admissible_constraints (all := sorts) (assignment := assignment)
    nested_constraints nested_scoped
  rw [hadm, List.mem_singleton] at hmem
  exact ⟨fun hx => hmem.mpr ⟨h, hx⟩, fun he => (hmem.mp he).2⟩

example : solveExpr sorts 5 nested = some [.bool, .bool, .int, .int, .int] := by decide

/-- Reflection gives the sort of the solved assignment. -/
example : HasSort [.bool, .bool, .int, .int, .int] nested .bool := by
  obtain ⟨x, hx, h⟩ := constraints_reflect (assignment := [.bool, .bool, .int, .int, .int])
    nested_constraints nested_scoped (by decide)
  cases hx
  exact h

/-! ## A conflicting candidate

`IF p0 = p1 THEN p1 < 0 ELSE p0`: `p1` is an integer, `p0` meets it through the
test, and the branches make `p0` Boolean. Generation succeeds, the constraints
are unsatisfiable, and every candidate is refuted by preservation. -/
private def conflicting : Expr Scalar :=
  .ite .bool (.eq .bool (.param 0) (.param 1)) (.binary .int .bool (.param 1) (.known .int)) (.param 0)

private theorem conflicting_constraints : constraints conflicting = .ok (.known .bool,
    [.fixed 0 .bool, .fixed 1 .int, .same 0 1]) :=
  rfl

/-- The all-`Int` candidate, which satisfies the test and the `THEN` branch, has no sort. -/
example (x : Scalar) : ¬ HasSort [.int, .int] conflicting x := fun h =>
  absurd ((constraints_preserve conflicting_constraints h).1) (by decide)

/-- No assignment of any length sorts it. -/
example (assignment : List Scalar) (x : Scalar) : ¬ HasSort assignment conflicting x := fun h => by
  have hc := (constraints_preserve conflicting_constraints h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    SortConstraints.Constraint.Holds] at hc
  obtain ⟨h0, h1, -, h01⟩ := hc
  rw [h0, h1] at h01
  cases h01

example : solveExpr sorts 2 conflicting = none := by decide

/-- A known-sort clash stops generation, and the stop is a proof of no sort. -/
example (assignment : List Scalar) (x : Scalar) :
    ¬ HasSort assignment (.binary .int .int (.param 0) (.known .bool)) x :=
  constraints_error (r := .conflict) rfl

/-- A form outside the fragment has no sort either. -/
example (assignment : List Scalar) (x : Scalar) :
    ¬ HasSort assignment (.after (.param 0) (.stop .outside)) x :=
  constraints_error (r := .outside) rfl

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``generate, ``constraints, ``solveExpr, ``hasSort_unique, ``generate_run_ok,
      ``generate_run_error, ``constraints_preserve, ``constraints_reflect, ``constraints_error,
      ``mem_admissible_constraints, ``solveExpr_sound, ``solveExpr_complete] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"

end Silmaril.Logic.Temporal.TLA.SortInference.Examples
