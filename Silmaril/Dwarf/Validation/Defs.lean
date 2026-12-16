module

public import Silmaril.Dwarf.Bindings.Local.Defs
public import Silmaril.Dwarf.Frame.Program.Defs
public import Silmaril.Dwarf.Location.Lists.Defs

/-! # Check a concrete local and its caller at the same instruction -/

@[expose] public section
namespace Silmaril.Dwarf.Validation

/-- Resolved debug metadata for one address space. An unresolved location
plan is distinct from an available value. -/
structure Debug where
  bindings : Bindings.Result (List Bindings.Binding)
  plan : Bindings.DieId → Option Location.Plan
  unwind : List Frame.Row

/-- Independent IR and call-entry observations of the same activation. -/
structure Expected where
  object : Bindings.Observation Location.Expected
  frameBase : Nat
  caller : Frame.Snapshot

inductive Failure where
  | width | cfa
  | frame (err : Frame.CheckError)
  | binding (err : Bindings.Problem)
  | identity | missingPlan
  | location (err : Location.Fault)
  | disagreement
  deriving DecidableEq, Repr

/-- Both checks see the same registers and little-endian bytes. Frame recovery
observes a missing word if any of the constituent bytes is unavailable. -/
def asFrame (w : Frame.Width) (m : Location.Machine) : Frame.Machine where
  width := w
  reg := m.reg
  load a := (m.load a w.bytes).toOption

def scope (b : Bindings.Binding) : List Location.Span :=
  b.locationScope

/-- Project the local storage portion of each plan for Bindings.validateLocal. -/
def Debug.storage (d : Debug) (id : Bindings.DieId) : Bindings.Result Location.Locations :=
  match d.plan id with
  | none => .error .unsupported
  | some p => .ok p.locals

def checkBinding (d : Debug) (b : Bindings.Binding) (m : Location.Machine)
    (e : Expected) : Except Failure Unit :=
  if b.observe e.object.value ≠ e.object then .error .identity
  else
    match d.plan b.entity.die with
    | none => .error .missingPlan
    | some p =>
      match p.check (scope b) m e.frameBase e.object.value with
      | .error err => .error (.location err)
      | .ok false => .error .disagreement
      | .ok true => .ok ()

/-- Require agreement of the supplied CFA, the computed CFA and the
independent caller before using any location expressions. -/
def check (d : Debug) (w : Frame.Width) (m : Location.Machine) (key : Bindings.Key)
    (e : Expected) : Except Failure Unit :=
  if m.size.bytes ≠ w.bytes then .error .width
  else if m.cfa ≠ some e.caller.cfa then .error .cfa
  else
    match Frame.validateAt d.unwind m.pc (asFrame w m) e.caller with
    | .error err => .error (.frame err)
    | .ok () =>
      match Bindings.lookup d.bindings m.pc key with
      | .error err => .error (.binding err)
      | .ok b => checkBinding d b m e

/-- Semantic correctness of one observation relative to the supplied reference. -/
def Correct (d : Debug) (w : Frame.Width) (m : Location.Machine) (key : Bindings.Key)
    (e : Expected) : Prop :=
  m.size.bytes = w.bytes ∧ m.cfa = some e.caller.cfa ∧
  Frame.AgreesAt d.unwind m.pc (asFrame w m) e.caller ∧
  ∃ rows b p, d.bindings = .ok rows ∧ Bindings.ValidBindings rows ∧
    Bindings.Unique rows (Bindings.Binding.Matches m.pc key) b ∧ b.owner.Active m.pc ∧
    b.observe e.object.value = e.object ∧ d.plan b.entity.die = some p ∧
    p.TrueAt (scope b) m e.frameBase e.object.value

end Silmaril.Dwarf.Validation
end
