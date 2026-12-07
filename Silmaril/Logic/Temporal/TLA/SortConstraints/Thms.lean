module

public import Silmaril.Logic.Temporal.TLA.SortConstraints.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.SortConstraints

/-! # `solve` against the enumeration reference -/

public section

namespace Silmaril.Logic.Temporal.TLA.SortConstraints

variable {α : Type} [DecidableEq α] {all : List α} {n : Nat} {cs : List (Constraint α)}

omit [DecidableEq α] in
/-- The enumeration contains exactly the length-`n` lists of sorts from `all`. -/
theorem mem_assignments {assignment : List α} :
    assignment ∈ assignments all n ↔ assignment.length = n ∧ ∀ x ∈ assignment, x ∈ all :=
  Proofs.Logic.Temporal.TLA.SortConstraints.mem_assignments

/-- Soundness: `solve` returns only admissible assignments. -/
theorem solve_sound {assignment : List α} (h : solve all n cs = some assignment) :
    assignment ∈ admissible all n cs :=
  Proofs.Logic.Temporal.TLA.SortConstraints.solve_sound h

/-- Completeness: if enumeration finds an admissible assignment, so does `solve`. -/
theorem solve_complete {witness : List α} (h : witness ∈ admissible all n cs) :
    (solve all n cs).isSome :=
  Proofs.Logic.Temporal.TLA.SortConstraints.solve_complete h

/-- `solve` answers the enumerated question. -/
theorem solve_isSome_iff : (solve all n cs).isSome ↔ admissible all n cs ≠ [] :=
  Proofs.Logic.Temporal.TLA.SortConstraints.solve_isSome_iff

/-- The decision through `solve`, without enumerating `all.length ^ n` assignments. -/
instance decideAdmissible : Decidable (admissible all n cs ≠ []) :=
  decidable_of_iff _ solve_isSome_iff

end Silmaril.Logic.Temporal.TLA.SortConstraints
