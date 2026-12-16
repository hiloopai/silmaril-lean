module

public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs

/-!
# The five SQLite mutex calls

Each completed locking call takes one scheduler tick. An edit records the
local tests performed before changing a slot. The tests are erased at runtime.
See the [contract and build profiles](README.md).
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex

variable {T α : Type}

/-- Ghost lifetime keys. In particular, `some 0` is distinct from NULL. -/
abbrev Handle := Option Nat

inductive Status where
  | ok | busy
  deriving DecidableEq, Repr

def Status.code : Status → Int
  | .ok => 0
  | .busy => 5

inductive Op where
  | alloc (id : Int)
  | enter (p : Handle)
  | attempt (p : Handle)
  | leave (p : Handle)
  | free (p : Handle)
  deriving DecidableEq, Repr

def Op.Reply : Op → Type
  | .alloc _ => Handle
  | .attempt _ => Status
  | .enter _ | .leave _ | .free _ => Unit

abbrev api : Interface := ⟨Op, Op.Reply⟩

/-- Fixed for one run. `noop` describes initialized non-debug stub methods.
`omitted` models the absence of the exported functions. -/
inductive Mode where
  | locking (supportsTry : Bool)
  | noop
  | omitted
  deriving DecidableEq, Repr

inductive Kind where
  | fixed
  | dynamic (recursive : Bool)
  deriving DecidableEq, Repr

/-- A held mutex has depth `extra + 1`. Retirement prevents ABA on ghost keys. -/
inductive Slot (T : Type) where
  | unused | retired
  | idle (kind : Kind)
  | held (kind : Kind) (owner : T) (extra : Nat)
  deriving DecidableEq, Repr

def Slot.owner : Slot T → Option T
  | .held _ t _ => some t
  | _ => none

structure State (T : Type) where
  next : Nat
  slot : Nat → Slot T

def Kind.placed (k : Nat) : Kind → Prop
  | .fixed => k < 12
  | .dynamic _ => 12 ≤ k

def Slot.valid (next k : Nat) : Slot T → Prop
  | .unused => next ≤ k
  | .retired => k < next ∧ 12 ≤ k
  | .idle kind => k < next ∧ kind.placed k
  | .held kind _ n => k < next ∧ kind.placed k ∧ (n = 0 ∨ kind = .dynamic true)

/-- Static keys are permanent. The cursor partitions used from unused keys.
Only recursive mutexes can have positive extra depth. -/
def State.Valid (s : State T) : Prop :=
  12 ≤ s.next ∧ ∀ k, (s.slot k).valid s.next k

/-- Preexisting keys 0 through 11 correspond to SQLite IDs 2 through 13. -/
def initial : State T := ⟨12, fun k => if k < 12 then .idle .fixed else .unused⟩

def State.owners (s : State T) : Mutex.Owners T := fun k => (s.slot k).owner

def State.put (s : State T) (k : Nat) (v : Slot T) : State T :=
  { s with slot := Function.update s.slot k v }

/-- An edit reads at most one slot. The old contents are checked by the
interpreter, independently of any abstract ownership or visibility protocol. -/
inductive Edit (s : State T) (t : T) where
  | keep
  | create (recursive : Bool) (fresh : s.slot s.next = .unused)
  | retire (k : Nat) (recursive : Bool) (idle : s.slot k = .idle (.dynamic recursive))
  | acquire (k : Nat) (kind : Kind) (idle : s.slot k = .idle kind)
  | release (k : Nat) (kind : Kind) (held : s.slot k = .held kind t 0)
  | depth (k old new : Nat) (held : s.slot k = .held (.dynamic true) t old)

variable {s : State T} {t : T}

def Edit.apply : Edit s t → State T
  | .keep => s
  | .create recursive _ => { s.put s.next (.idle (.dynamic recursive)) with next := s.next + 1 }
  | .retire k .. => s.put k .retired
  | .acquire k kind _ => s.put k (.held kind t 0)
  | .release k kind _ => s.put k (.idle kind)
  | .depth k _ n _ => s.put k (.held (.dynamic true) t n)

/-- Only a change of owner generates an acquire/release edge. -/
def Edit.edge : Edit s t → Option Mutex.Op
  | .acquire k .. => some (.lock k)
  | .release k .. => some (.unlock k)
  | _ => none

inductive Fault where
  | stale | reentry | nonOwner | staticFree | heldFree
  deriving DecidableEq, Repr

/-- Diagnostic rejections outside the modeled domain. These are not C return codes. -/
inductive Error where
  | invalidId | missingSymbol | malformedState
  deriving DecidableEq, Repr

inductive Outcome (s : State T) (t : T) (α : Type) where
  | done (reply : α) (edit : Edit s t)
  | blocked
  | ub (reason : Fault)
  | error (reason : Error)

/-- Failure of initialization or dynamic allocation returns NULL. -/
def allocate (s : State T) (t : T) (available : Bool) (id : Int) : Outcome s t Handle :=
  if id < 0 ∨ id > 13 then .error .invalidId
  else if !available then .done none .keep
  else if id ≥ 2 then .done (some (id.toNat - 2)) .keep
  else match h : s.slot s.next with
    | .unused => .done (some s.next) (.create (id == 1) h)
    | _ => .error .malformedState

/-- Shared acquisition logic. The caller supplies the contention outcome. -/
def acquire [DecidableEq T] (s : State T) (t : T) (k : Nat) (ok : α)
    (contended : Outcome s t α) (supported : Bool) : Outcome s t α :=
  match h : s.slot k with
  | .unused | .retired => .ub .stale
  | .idle kind => if supported then .done ok (.acquire k kind h) else contended
  | .held (.dynamic true) u n =>
      if eq : u = t then
        if supported then .done ok (.depth k n (n + 1) (eq ▸ h)) else contended
      else contended
  | .held _ u _ => if u = t then .ub .reentry else contended

def leave [DecidableEq T] (s : State T) (t : T) (k : Nat) : Outcome s t Unit :=
  match h : s.slot k with
  | .unused | .retired => .ub .stale
  | .idle _ => .ub .nonOwner
  | .held kind u 0 =>
      if eq : u = t then .done () (.release k kind (eq ▸ h)) else .ub .nonOwner
  | .held (.dynamic true) u (n + 1) =>
      if eq : u = t then .done () (.depth k (n + 1) n (eq ▸ h)) else .ub .nonOwner
  | .held _ _ _ => .error .malformedState

def free (s : State T) (t : T) (k : Nat) : Outcome s t Unit :=
  match h : s.slot k with
  | .unused | .retired => .ub .stale
  | .idle .fixed | .held .fixed .. => .ub .staticFree
  | .held (.dynamic _) .. => .ub .heldFree
  | .idle (.dynamic recursive) => .done () (.retire k recursive h)

/-- The release NOOP backend and the internal OMIT macros on evaluated
arguments. No identity, exclusion or publication guarantee applies. -/
def stub : (c : Op) → c.Reply
  | .alloc _ => some 8
  | .attempt _ => .ok
  | .enter _ | .leave _ | .free _ => ()

/-- Deterministic given one allocation choice. Blocked and faulting requests
have no successor. The ABI has no error reply for void calls. -/
def step [DecidableEq T] (mode : Mode) (available : Bool) (s : State T) (t : T)
    (c : Op) : Outcome s t c.Reply :=
  match mode with
  | .omitted => .error .missingSymbol
  | .noop => .done (stub c) .keep
  | .locking supported =>
    match c with
    | .alloc id => allocate s t available id
    | .enter none | .leave none | .free none => .done () .keep
    | .attempt none => .done .ok .keep
    | .enter (some k) => acquire s t k () .blocked true
    | .attempt (some k) => acquire s t k Status.ok (.done .busy .keep) supported
    | .leave (some k) => leave s t k
    | .free (some k) => free s t k

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex
