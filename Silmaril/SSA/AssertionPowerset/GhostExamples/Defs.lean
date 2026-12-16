module

public import Silmaril.SSA.AssertionPowerset.Ghost.Thms

/-! # Counterexamples for assume and inhale from Krishnaswami's §5.3 -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Ghost

/-- The supplied cell may contain either bit. -/
def bits : Set (Heap Nat Bool) := Set.range (Heap.cell 0)

/-- Read the bit, reset the cell, and return a function of the old bit. -/
noncomputable def reset (f : Bool → Bool) : Beh (Heap Nat Bool) Bool :=
  seq (Heap.read 0) (fun b => seq (Heap.write 0 false) (fun _ => ret (f b)))

end Silmaril.SSA.AssertionPowerset.Ghost
