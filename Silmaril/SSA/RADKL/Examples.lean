module

public import Silmaril.SSA.RADKL.Boundary.Thms

/-! Public clients of the read-only comparison. See the
[guide](../../../docs/projects/compilers/ssa-v2/comparisons/ra-dkl.md). -/

@[expose] public section

namespace SSA.RADKL.Examples

open Nom Silmaril.SSA.RAMovingFrame

/-- Read at a location selected by the two previous replies. -/
def select (a b : Bool) : Code 3 Bool Bool :=
  Code.load (if a = b then 1 else 2)

/-- Any outcome after reusing the first reply is permitted with two reads.
This remains true when the shared histories grow between transitions. -/
theorem reuse : Refines (.ask 0 fun v => select v v) (.ask 0 fun v => .ask 0 (select v)) :=
  refines_abstract (reuse_read 0 select)

/-- Apply the equivalence to a particular pinned store. -/
example (h : RA.WStore ℕ Bool) (ok : h ∈ compatible 1 Bool) :
    LogRefAt false (lower Boundary.discard) (lower Boundary.skip) h :=
  abstract_iff_log.mp Boundary.abstract_strict.1 h ok

example : ¬ Refines Boundary.inspect Boundary.skip :=
  fun ref => Boundary.interruption.2.2 (abstract_iff_concrete.mp ref _ _ _ _ Boundary.interruption.2.1)

end SSA.RADKL.Examples
