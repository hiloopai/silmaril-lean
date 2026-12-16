module

public import Silmaril.SSA.PowersetComparison.Transport.Thms
public import Silmaril.SSA.AssertionPowerset.HeapRules.Thms

/-! An allocator with a distinguished supply of addresses for testing
Neel Krishnaswami's powerset heap rules. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison

open AssertionPowerset HeapTheory Silmaril.Relational.UB

/-- Return any vacant address in the supply. Heaps may use all addresses. -/
def allocIn {L V : Type} [DecidableEq L] (B : Set L) (v : V) : Beh (Heap L V) L :=
  fun h => Catastrophic.defined {p | p.1 ∈ B ∧ h.get p.1 = none ∧ p.2 = h.put p.1 (some v)}

/-- Read, write, free and all pure operations retain their interpretations. -/
def reserve (D : Data) [DecidableEq D.Loc] (B : Set D.Loc) : Actions D.spec
  | .read => Heap.read
  | .write => fun p => Heap.write p.1 p.2
  | .alloc => allocIn B
  | .free => Heap.free

end Silmaril.SSA.PowersetComparison
