module

public import Silmaril.Semantics.MaurerUB.Defs

/-! Refinement keeps the state space, operation and instruction identities,
interpretation and encoding fixed. Only the partial transition table varies. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

universe u v

namespace Computer

variable (C : Computer.{u})

/-- Replace the table by the least sufficient submodel of this reference
when the requests are feasible. -/
noncomputable def least {ι : Type v} (d : ι → MaurerWP.Request C.Op C.State) : Computer.{u} :=
  C.withStep (MaurerWP.least C.step d)

end Computer

namespace Machine

variable (H : Machine.{u})

/-- Exactly the instruction tables realizable on the fixed interpretation. -/
def Coherent (m : MaurerWP.Model H.A H.State) : Prop :=
  ∀ a b, H.op a = H.op b → m a = m b

open Classical in
/-- Realize a coherent table. Unnamed operations are left undefined. -/
noncomputable def liftTable (m : MaurerWP.Model H.A H.State) :
    MaurerWP.Model H.computer.Op H.State :=
  fun o => if h : ∃ a, H.op a = o then m h.choose else fun _ => none

variable {ι : Type v} (d : ι → MaurerWP.Request H.A H.State)

/-- Translate each word before taking the footprint so shared operations
are restricted uniformly. Start states and final-state predicates are unchanged. -/
def requests (i : ι) : MaurerWP.Request H.computer.Op H.State :=
  ⟨(d i).word.map H.op, (d i).start, (d i).post⟩

noncomputable def least : Machine.{u} :=
  H.withStep (MaurerWP.least H.computer.step (H.requests d))

end Machine
end Silmaril.Semantics.MaurerUB
