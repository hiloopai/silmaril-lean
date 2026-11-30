module

public import Silmaril.Servers.Redis.Data.Hash.Defs
public import Silmaril.Servers.Redis.Data.Lists.Defs
public import Silmaril.Servers.State.Reduct.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Sequential

abbrev Step (Req : Type) := Store → Req → Response × Store
abbrev Schedule (Req : Type) := List (Nat × Req)
abbrev Observation (Req : Type) := List (State.Op Req Response) × Store

/-- Dispatch deterministic handlers that operate on the same store. -/
def sumStep {Left Right : Type} (left : Step Left) (right : Step Right) :
    Step (Sum Left Right) :=
  fun store => Sum.elim (left store) (right store)

/-- Dispatch relations on the same store, retaining every outcome of the selected handler. -/
def sumAtomic {Left Right : Type} (left : State.Atomic Store Left Response)
    (right : State.Atomic Store Right Response) : State.Atomic Store (Sum Left Right) Response :=
  fun store => Sum.elim (left store) (right store)

def mapSchedule {Req Req' : Type} (f : Req → Req') (schedule : Schedule Req) : Schedule Req' :=
  schedule.map fun (id, command) => (id, f command)

def mapObservation {Req Req' : Type} (f : Req → Req') (result : Observation Req) :
    Observation Req' :=
  (result.1.map (State.Op.map f id), result.2)

/-- The foundation commands and the additional nonblocking list forms. -/
abbrev Request := Sum Data.Command Lists.Command

abbrev ofData : Data.Command → Request := Sum.inl
abbrev ofList : Lists.Command → Request := Sum.inr

def step (limits : Limits) : Step Request :=
  sumStep (Data.step limits) (fun store command => Lists.step limits store (.inr command))

def atomic (limits : Limits) : State.Atomic Store Request Response :=
  State.Atomic.ofFun (step limits)

abbrev run (limits : Limits) := Redis.runSchedule (step limits)

/-- The deterministic requests extended with hash forms, with sequential runs given by
`State.Legal`. -/
abbrev RequestWithHash := Sum Request Hash.Command

def atomicWithHash (limits : Limits) : State.Atomic Store RequestWithHash Response :=
  sumAtomic (atomic limits) Hash.atomic

end Silmaril.Servers.Redis.Data.Sequential

end
