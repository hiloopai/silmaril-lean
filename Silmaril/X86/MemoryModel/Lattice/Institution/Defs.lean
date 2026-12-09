module

public import Silmaril.Logic.Institution.Admission.Defs
public import Silmaril.X86.MemoryModel.Lattice.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic

/-!
# The SC–TSO–XL checker lattice

The three configurations form a finite chain (`Fin 3` with its Mathlib lattice),
ordered from fewer allowed executions to more. Their interpretation uses the existing
axiomatic predicates on the same `Axiomatic.Exec` domain. This is not a classification
of all memory models. Cerberus RC11 is separate follow-on work: no comparison with
TSO is assumed, and any such comparison would need a justified common candidate domain.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.Lattice

open Silmaril.Logic.Institution Silmaril.X86.MemoryModel.Axiomatic

/-- The finite lattice of these three configurations: meet and join are min and max. -/
abbrev Checker := Fin 3

namespace Checker

abbrev sc : Checker := 0
abbrev tso : Checker := 1
abbrev xl : Checker := 2

/-- The existing allowed-execution predicates, viewed as sets of candidates. -/
def admits (c : Checker) : Admission.Predicate Exec :=
  match c.val with
  | 0 => {x | Lattice.sc x}
  | 1 => {x | Lattice.tso x}
  | _ => {x | Lattice.xl x}

end Checker
end Silmaril.X86.MemoryModel.Lattice
