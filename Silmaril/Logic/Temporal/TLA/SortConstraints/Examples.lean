module

import Silmaril.Logic.Temporal.TLA.SortConstraints.Thms
import Silmaril.Logic.Temporal.TLA.Kernel.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Kernel checks of `solve` over the two TLA+ scalar sorts, and a transitive audit
of the axioms its laws use. -/

namespace Silmaril.Logic.Temporal.TLA.SortConstraints.Examples

open Kernel (Scalar)

private def sorts : List Scalar := [.int, .bool]

-- Free parameters take the first sort; equalities propagate a fixed sort.
example : solve sorts 3 [.same 0 2, .fixed 2 .bool] = some [.bool, .int, .bool] := by decide
example : solve sorts 2 [] = some [.int, .int] := by decide
-- Conflicts: directly, through a chain of equalities, and at a missing position.
example : solve sorts 2 [.fixed 0 .int, .fixed 0 .bool] = none := by decide
example : solve sorts 3 [.fixed 0 .int, .same 0 1, .same 1 2, .fixed 2 .bool] = none := by decide
example : solve sorts 2 [.same 0 2] = none := by decide
example : solve sorts 2 [.fixed 5 .int] = none := by decide

-- Agreement with enumeration on small cases.
example : (solve sorts 3 [.same 0 1, .fixed 1 .bool]).isSome =
    !(admissible sorts 3 [.same 0 1, .fixed 1 .bool]).isEmpty := by decide
example : (solve sorts 3 [.same 0 1, .fixed 1 .bool, .fixed 0 .int]).isSome =
    !(admissible sorts 3 [.same 0 1, .fixed 1 .bool, .fixed 0 .int]).isEmpty := by decide

-- Twelve parameters, without enumerating 4096 assignments.
example : solve sorts 12 [.fixed 11 .bool, .same 11 0, .same 0 5, .fixed 3 .int] =
    some [.bool, .int, .int, .int, .int, .bool, .int, .int, .int, .int, .int, .bool] := by decide

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``solve, ``admissible, ``mem_assignments, ``solve_sound, ``solve_complete,
      ``solve_isSome_iff, ``decideAdmissible] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"

end Silmaril.Logic.Temporal.TLA.SortConstraints.Examples
