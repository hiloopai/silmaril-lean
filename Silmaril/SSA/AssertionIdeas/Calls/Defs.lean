module

public import Silmaril.SSA.AssertionIdeas.Promotion.Thms
public import Silmaril.SSA.AssertionIdeas.Flow.Thms

/-! # Two tests of the call hypothesis for cell promotion (§§5.5 and 5.9) -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Promotion

open AssertionPowerset
variable {L V : Type}

/-- Allocate and free *another* cell, returning its address. The
private value initializes that visible allocation. -/
noncomputable def temporaryBlock [DecidableEq L] (_ : Unit) : Block L V Unit L :=
  .read fun v => .call (Heap.alloc v) fun l => .call (Heap.free l) fun _ => .exit l

/-- A local, read-only action that sees whether the heap is empty. -/
noncomputable def emptyTest (_ : Unit) : Block L V Unit Unit :=
  .call (Ghost.guard {Heap.empty} (ret ())) .exit

end Silmaril.SSA.AssertionIdeas.Promotion
