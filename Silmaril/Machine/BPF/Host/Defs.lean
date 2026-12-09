module

public import Silmaril.Machine.BPF.Host.Calls

/-! Execute Extended instructions while observing one Linux Programs invocation. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Host
open Programs
variable {α : Type}

/-- Classify the instruction just executed. Disabled memory families have no
observation, even if the low-level observer is called without the entry checks. -/
def events? (a : Adapter α) (m : Store) (s t : VM) : ISA.Extended.Concrete → Option (List Event)
  | .helper h => callEvents? a (.inl h) s t
  | .kfunc k => callEvents? a (.inr k) s t
  | .core (.load size dst base off) =>
      memoryEvents? a.profile m s t size base off (some dst) false
  | .core (.loadSigned size dst base off) =>
      memoryEvents? a.profile m s t (Extended.small size) base off (some dst) true
  | .core (.store size base off _) =>
      memoryEvents? a.profile m s t size base off none false
  | .core (.atomic ..) | .core (.loadAbs ..) | .core (.loadInd ..) => none
  | .core _ => some []

/-- Update the host from observations of the actual VM step. In particular the
next call sees previous stores. Call replay checks R0 against the pure handler. -/
def advance? (a : Adapter α) (code : Code) (s t : VM) (host : State α) :
    Option (List Event × State α) := do
  let i ← Extended.fetch code s.pc
  let es ← events? a host.ctx s t i
  let next ← replay? a.profile a.handle host es
  return (es, next)

inductive Error where
  | encoding | layout | observation | fuel | vm (fault : Extended.Fault) | verdict
  deriving DecidableEq, Repr

structure Result (α : Type) where
  vm : VM
  host : State α
  events : List Event
  word : Extended.Word
  verdict : Verdict

/-- Instruction fuel and slot offsets are exactly those of Extended. -/
def loop (a : Adapter α) (code : Code) : Nat → VM → State α → Except Error (Result α)
  | 0, _, _ => .error .fuel
  | n+1, s, host =>
      match Extended.step config code (oracle a host) s with
      | .stop (.fault why) _ => .error (.vm why)
      | .stop (.exit word) t =>
          match a.profile.hook.exit? (UInt64.ofBitVec word) with
          | none => .error .verdict
          | some v => .ok ⟨t, host, [], word, v⟩
      | .next t =>
          match advance? a code s t host with
          | none => .error .observation
          | some (es, next) =>
              match loop a code n t next with
              | .error e => .error e
              | .ok r => .ok { r with events := es ++ r.events }

def run (a : Adapter α) (code : Code) (fuel : Nat) (host : State α) : Except Error (Result α) :=
  if !code.all (ISA.Extended.wellFormed .linux618 features) then .error .encoding
  else if !(layoutOK (layout a.profile) && storeOK (layout a.profile) host.ctx) then .error .layout
  else loop a code fuel (initial a.profile host.ctx) host

def runBytes (a : Adapter α) (bs : List ISA.Byte) (fuel : Nat) (host : State α) :
    Except Error (Result α) :=
  match ISA.Extended.fromBytes config.host .linux618 features bs with
  | none => .error .encoding
  | some code => run a code fuel host

/-- The corresponding time-indexed Extended driver. At time i it uses the
host after i monitored steps. It fails closed past a stop or failed update.
This is a specification of the schedule. The loop above computes it online. -/
def driver (a : Adapter α) (code : Code) (s : VM) (host : State α) :
    Extended.Driver ISA.Imm ISA.Extended.KfuncId Unit
  | 0 => oracle a host
  | i+1 =>
      match Extended.step config code (oracle a host) s with
      | .next t =>
          match advance? a code s t host with
          | some (_, next) => driver a code t next i
          | none => Extended.noCalls 0
      | .stop .. => Extended.noCalls 0

end Silmaril.Machine.BPF.Host
