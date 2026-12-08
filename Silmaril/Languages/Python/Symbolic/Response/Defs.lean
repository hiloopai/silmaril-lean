module

public import Silmaril.Languages.Python.Machine.Response.Defs
public import Silmaril.Semantics.SOS.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.Response
open Core.Closure.Generator Machine.Response Semantics.SOS

/-- Structured judgments retain the incoming answer and the entire residual. -/
inductive Judgment where
  | response (heap : Heap) (address : Nat) (value : Local)
  | write (frame : Frame) (slot : Nat) (value : Local) (residual : Frame)
  | step (before : Memory) (reply : Reply) (after : Memory)

inductive Instance (service : Service) : Rule Judgment → Prop where
  | response {heap address value}
      (allocated : address < heap.length) (accepted : service heap address = some value) :
      Instance service ⟨[], .response heap address value⟩
  | write {frame slot value residual}
      (defined : frame.write slot value = .ok residual) :
      Instance service ⟨[], .write frame slot value residual⟩
  | pull {heap frame active value residual}
      (suspended : frame.loop = some active) (waiting : active.pending = none) :
      Instance service ⟨[.response heap active.iterator value,
        .write (continuation frame active) active.target value residual],
        .step ⟨heap, frame⟩ (.value value) ⟨heap, residual⟩⟩

def rules (service : Service) : Set (Rule Judgment) := { rule | Instance service rule }

def Meaning (service : Service) : Judgment → Prop
  | .response heap address value => address < heap.length ∧ service heap address = some value
  | .write frame slot value residual => frame.write slot value = .ok residual
  | .step before reply after => Machine.Response.Step service before reply after

/-- A finite candidate supplies the response, active frame and exact residual.
The checker does not drop the partial frame-write condition. -/
structure Candidate where
  active : Loop
  value : Local
  residual : Frame
  deriving DecidableEq, Repr

def Valid (service : Service) (before : Memory) (candidate : Candidate) : Prop :=
  before.frame.loop = some candidate.active ∧ candidate.active.pending = none ∧
  candidate.active.iterator < before.heap.length ∧
  service before.heap candidate.active.iterator = some candidate.value ∧
  (continuation before.frame candidate.active).write candidate.active.target candidate.value =
    .ok candidate.residual

instance : DecidableEq (Except Fault Frame) := fun left right => by
  cases left with
  | error a => cases right with
    | error b => exact decidable_of_iff (a = b) ⟨congrArg Except.error, Except.error.inj⟩
    | ok _ => exact isFalse (fun h => nomatch h)
  | ok a => cases right with
    | error _ => exact isFalse (fun h => nomatch h)
    | ok b => exact decidable_of_iff (a = b) ⟨congrArg Except.ok, Except.ok.inj⟩

instance (service : Service) (before : Memory) (candidate : Candidate) :
    Decidable (Valid service before candidate) := by unfold Valid; infer_instance

def check (service : Service) (before : Memory) (candidate : Candidate) : Bool :=
  decide (Valid service before candidate)

/-- Retain answers, not just tree shapes. The schedule is an explicit input. -/
def answers (service : Service) (before : Memory) (candidates : List Candidate) : List Candidate :=
  candidates.filter (check service before)

end Silmaril.Languages.Python.Symbolic.Response
