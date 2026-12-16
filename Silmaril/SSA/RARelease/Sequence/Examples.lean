module

public import Silmaril.SSA.RARelease.Sequence.Packing.Thms
public import Silmaril.SSA.RARelease.Sequence.Readback.Thms

/-! Public clients of the comparison for alternating RA programs. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Examples

/-- Forwarding a stored value into another release followed by a load. -/
def send (v : Bool) : Prog 2 Bool Bool := .put 1 v (.get 0 .ret)

theorem send_exact (v : Bool) :
    Matches (.put 0 v (send v)) (.put 0 v (.get 0 send)) :=
  Sequence.refines_iff.mp (eliminate 0 v send)

/-- Recover the full trace comparison on the read-prefix sublanguage
from the alternating exact rational order. -/
theorem prefix_abstract {n : ℕ} {p q : Program n Bool Bool}
    (r : Matches (ofProgram p) (ofProgram q)) :
    Traces.Incl (Traces.abstractDen p) (Traces.abstractDen q) := by
  apply RARelease.refines_abstract
  simpa only [ofProgram_tree] using Sequence.refines_iff.mpr r

/-- A single reserved vacancy per gap suffices for the readback program. -/
theorem readback_budget : (readback (n := 1) 0 false).budget = 1 := by
  simp [readback, Prog.budget, ← Nat.le_zero, Finset.sup_le_iff]

end SSA.RARelease.Sequence.Examples
