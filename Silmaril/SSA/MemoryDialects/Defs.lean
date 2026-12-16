module

public import Silmaril.Semantics.Operational.Determinism.Defs
public import Silmaril.Semantics.ReadWrite.Defs
public import Mathlib.Logic.Function.Basic

/-!
# Memory dialects for Neel Krishnaswami's concurrent SSA

These finite labelled machines are new Silmaril work. See the
[attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md) for Neel Krishnaswami's
*SSA v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`, and the
[guide](../../../docs/ssa/guides/ssa-memory-dialects.md) for the source interfaces
and differences from the scheduler and RA machine.
-/

@[expose] public section

namespace Silmaril.SSA.MemoryDialects

variable {V : Type}

abbrev Heap (V : Type) := Nat → Option V
abbrev Buffer (V : Type) := Semantics.ReadWrite.WriteTrace Nat V

/-- Read values, allocation names and CAS success bits are *replies* in the log. -/
inductive Access (V : Type) where
  | read (value : V)
  | write (value : V)
  | alloc (initial : V)
  | cas (expected desired : V) (success : Bool)
  deriving DecidableEq, Repr

/-- The resulting cell. Absence rejects an invalid access or an impossible reply. -/
def Access.effect [DecidableEq V] : Access V → Option V → Option V
  | .alloc v, none => some v
  | .read v, some old => if v = old then some old else none
  | .write v, some _ => some v
  | .cas x y true, some old => if x = old then some y else none
  | .cas x _ false, some old => if x = old then none else some old
  | _, _ => none

def Access.writes : Access V → Bool
  | .read _ => false
  | .cas _ _ success => success
  | .alloc _ | .write _ => true

/-- Cell kinds are fixed per address. Allocation initializes either kind. -/
def Access.accepts (atomic : Bool) : Access V → Bool
  | .read _ | .write _ => !atomic
  | .cas .. => atomic
  | .alloc _ => true

/-- Only ordinary loads and stores participate in the race check. -/
def Access.ordinary : Access V → Bool
  | .read _ | .write _ => true
  | .alloc _ | .cas .. => false

def Access.drains : Access V → Bool
  | .read _ | .write _ => false
  | .alloc _ | .cas .. => true

inductive Sync where
  | fence
  | fork (child : Nat)
  | finish
  | join (child : Nat)
  | detach (child : Nat)
  | newLock (lock : Nat)
  | acquire (lock : Nat)
  | release (lock : Nat)
  | destroy (lock : Nat)
  deriving DecidableEq, Repr

inductive Event (V : Type) where
  | cell (thread address : Nat) (access : Access V)
  | sync (thread : Nat) (op : Sync)
  deriving DecidableEq, Repr

inductive Thread where
  | unused | running | detached | ended | retired
  deriving DecidableEq, Repr

def Thread.live : Thread → Bool
  | .running | .detached => true
  | .unused | .ended | .retired => false

inductive Lock where
  | unused | free | held (owner : Nat) | destroyed
  deriving DecidableEq, Repr

structure Control where
  thread : Nat → Thread
  lock : Nat → Lock
  atomic : Nat → Bool

/-- The main thread has no join handle. Each sort has its own fresh names. -/
def Control.initial (atomic : Nat → Bool) : Control :=
  ⟨Function.update (fun _ => .unused) 0 .detached, fun _ => .unused, atomic⟩

inductive Reply where
  | ok (next : Control)
  | wait
  | fault

/-- No name recycling. Only the owner can release a mutex. -/
def Control.step (c : Control) (t : Nat) (op : Sync) : Reply :=
  if !(c.thread t).live then .fault else
  let thread := fun i s => Reply.ok { c with thread := Function.update c.thread i s }
  let lock := fun i s => Reply.ok { c with lock := Function.update c.lock i s }
  match op with
  | .fence => .ok c
  | .fork i => if c.thread i = .unused then thread i .running else .fault
  | .finish => thread t (if c.thread t = .running then .ended else .retired)
  | .join i =>
      match c.thread i with
      | .ended => thread i .retired
      | .running => .wait
      | _ => .fault
  | .detach i =>
      match c.thread i with
      | .running => thread i .detached
      | .ended => thread i .retired
      | _ => .fault
  | .newLock i => if c.lock i = .unused then lock i .free else .fault
  | .acquire i =>
      match c.lock i with
      | .free => lock i (.held t)
      | .held _ => .wait
      | _ => .fault
  | .release i => if c.lock i = .held t then lock i .free else .fault
  | .destroy i => if c.lock i = .free then lock i .destroyed else .fault

structure World (V : Type) where
  heap : Heap V
  control : Control

def World.initial (heap : Heap V) (atomic : Nat → Bool := fun _ => false) : World V :=
  ⟨heap, .initial atomic⟩

def World.put (s : World V) (a : Nat) (v : V) : World V :=
  { s with heap := Function.update s.heap a (some v) }

/-- Successful SC transitions. Reads and failed CAS preserve the heap extensionally. -/
inductive SCStep [DecidableEq V] : World V → Event V → World V → Prop where
  | cell {s t a k v} : (s.control.thread t).live → k.accepts (s.control.atomic a) →
      k.effect (s.heap a) = some v →
      SCStep s (.cell t a k) (s.put a v)
  | sync {s t op c} : s.control.step t op = .ok c →
      SCStep s (.sync t op) { s with control := c }

structure Buffered (V : Type) where
  shared : World V
  queue : Nat → Buffer V

def World.embed (s : World V) : Buffered V := ⟨s, fun _ => []⟩

/-- Replay queued writes oldest to newest, so the last matching write wins. -/
def overlay (h : Heap V) (q : Buffer V) : Heap V :=
  q.foldl (fun m w => Function.update m w.1 (some w.2)) h

def Buffered.view (s : Buffered V) (t : Nat) : Heap V :=
  overlay s.shared.heap (s.queue t)

def Buffered.enqueue (s : Buffered V) (t a : Nat) (v : V) : Buffered V :=
  { s with queue := Function.update s.queue t (s.queue t ++ [(a, v)]) }

def Buffered.after (s : Buffered V) (t a : Nat) (k : Access V) (v : V) : Buffered V :=
  match k with
  | .read _ => s
  | .write _ => s.enqueue t a v
  | .alloc _ | .cas .. => { s with shared := s.shared.put a v }

/-- TSO instruction issue. All control actions, allocation and CAS are full local barriers. -/
inductive TSOStep [DecidableEq V] : Buffered V → Event V → Buffered V → Prop where
  | cell {s t a k v} : (s.shared.control.thread t).live →
      k.accepts (s.shared.control.atomic a) → (k.drains → s.queue t = []) → k.effect (s.view t a) = some v →
      TSOStep s (.cell t a k) (s.after t a k v)
  | sync {s t op c} : s.queue t = [] → s.shared.control.step t op = .ok c →
      TSOStep s (.sync t op) { s with shared := { s.shared with control := c } }

/-- The scheduler may silently commit the oldest entry of any nonempty queue. -/
inductive Flush : Buffered V → Buffered V → Prop where
  | head {s t a v rest} : s.queue t = (a, v) :: rest →
      Flush s ⟨s.shared.put a v, Function.update s.queue t rest⟩

def Control.done (c : Control) : Prop := ∀ t, (c.thread t).live = false

def Buffered.drained (s : Buffered V) : Prop := ∀ t, s.queue t = []

def sc (V : Type) [DecidableEq V] :
    Semantics.Operational.Labelled (World V) (Event V) (Heap V) where
  step s e s' := match e with
    | some op => SCStep s op s'
    | none => False
  observe s o := s.control.done ∧ o = .returned s.heap

def tso (V : Type) [DecidableEq V] :
    Semantics.Operational.Labelled (Buffered V) (Event V) (Heap V) where
  step s e s' := match e with
    | some op => TSOStep s op s'
    | none => Flush s s'
  observe s o := s.drained ∧ s.shared.control.done ∧ o = .returned s.shared.heap

/-- Every pending write is to a mapped ordinary cell and belongs to a live thread. -/
def Buffered.valid (s : Buffered V) : Prop :=
  ∀ t a v, (a, v) ∈ s.queue t → (s.shared.heap a).isSome ∧ (s.shared.control.thread t).live ∧
    s.shared.control.atomic a = false

end Silmaril.SSA.MemoryDialects
