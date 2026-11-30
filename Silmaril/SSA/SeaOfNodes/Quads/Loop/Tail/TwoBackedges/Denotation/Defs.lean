module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Defs
public import Silmaril.Semantics.Elgot.Defs

/-! Partial denotation of the original two-backedge quad loop. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges

open Diamond (Model Signature ValueSort sortValue)
open Blocks (Bank)

universe u v w

variable {Data : Type u} {Op : Signature.{u, v} Data}
variable {regs : List (ValueSort Data)} {out : ValueSort Data}
variable (p : Program Op regs out) (m : Model.{u, v, w} Op)

/-- The loop body returns a value or continues with the complete bank supplied
by the selected feedback block. The feedback occurrence is internal to the
transfer, and the result is lifted to the bank's universe for iteration. -/
def Program.iterationBody (old : Bank (regs := regs) m) :
    Part (ULift.{u} (sortValue m.value out) ⊕ Bank (regs := regs) m) :=
  Part.some ((p.step m old).map ULift.up Prod.snd)

/-- Evaluate the typed preheader once, then take the partial Elgot iteration
of the typed header, dispatch and feedback transfer. -/
noncomputable def Program.denote (input : Bank (regs := regs) m) : Part (sortValue m.value out) :=
  (Silmaril.Elgot.Part.run (p.iterationBody m) (p.preheader.eval m input)).map ULift.down

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges
