module

public import Silmaril.Machine.BehSet.Defs
public import Silmaril.Machine.BehSet.Thms

/-! # Behaviour sets: complete lattice on raw trace predicates

Re-exports `BehSet`, `Refines`, `PrefixClosed`, `ExtensionClosed`, and the
complete-lattice and law-closure theorems.

Refinement direction: `A ≤ B` (`A ⊆ B`) means A is a stricter implementation
of B — every A-trace is also a B-trace.  SC ≤ TSO is proved in
`Machine.MemoryModel.ScTso`.
-/
