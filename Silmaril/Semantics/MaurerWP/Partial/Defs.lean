module

public import Silmaril.Semantics.MaurerUB.Defs
public import Silmaril.Semantics.MaurerWP.Footprint.Defs

/-! Least models bundled as partial Maurer computers and machines. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerWP.Partial

open MaurerUB
universe u j
variable {ι : Type j}

noncomputable def leastComputer (C : Computer.{u}) (d : ι → Request C.Op C.State) :
    Computer.{u} :=
  C.withStep (least C.step d)

/-- The operation, rather than its name or its reply cell, identifies a transition. -/
def opRequests (H : Machine.{u}) (d : ι → Request H.A H.State) :
    ι → Request H.computer.Op H.State :=
  fun i => ⟨(d i).word.map H.op, (d i).start, (d i).post⟩

/-- Preserve the entire interface. Change only the partial operation table. -/
noncomputable def leastMachine (H : Machine.{u}) (d : ι → Request H.A H.State) :
    Machine.{u} :=
  H.withStep (least H.computer.step (opRequests H d))

/-- Strict requirements with an additional joint predicate on the final state
and reply list. Both observations must be defined. -/
def SatisfiesWithReplies (H : Machine.{u}) (d : ι → Request H.A H.State)
    (accept : ι → H.State → List Bool → Prop) : Prop :=
  ∀ i, ∃ t bs, H.run (d i).word (d i).start = some t ∧
    H.replies (d i).word (d i).start = some bs ∧ (d i).post t ∧ accept i t bs

end Silmaril.Semantics.MaurerWP.Partial
