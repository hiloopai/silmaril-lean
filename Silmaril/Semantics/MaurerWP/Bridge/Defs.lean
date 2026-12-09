module

public import Silmaril.Semantics.MaurerMachine.Defs
public import Silmaril.Semantics.MaurerWP.Footprint.Defs

/-! Operation models induce action models. Actions with the same operation then
share definedness and state updates. Their reply cells may still differ. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerWP

open MaurerMachine
universe u j
variable (H : Machine.{u}) {ι : Type j}

/-- Interpret each action using a partial step on the underlying operations. -/
def liftOps (m : Model H.computer.Op H.State) : Model H.A H.State :=
  fun a => m (H.op a)

/-- Translate final-state requirements to the underlying operation alphabet. -/
def opRequests (d : ι → Request H.A H.State) : ι → Request H.computer.Op H.State :=
  fun i => ⟨(d i).word.map H.op, (d i).start, (d i).post⟩

end Silmaril.Semantics.MaurerWP
