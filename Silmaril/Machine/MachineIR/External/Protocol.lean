module

public import Silmaril.Machine.MachineIR.External.Heap

/-! A linearized protocol for completed, process-local pthread operations.
Thread completion is supplied by the scheduler. Mutex contention alone does
not produce a successful acquisition. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.External
open Silmaril.X86 (Word)
open Silmaril.Machine.SQLite

/-- Zero is the main thread. Names are generations, never raw addresses. -/
abbrev Name := Nat

structure Mutex where
  name : Name
  recursive : Bool
  /-- The second component counts acquisitions in excess of the first. -/
  holder : Option (Name × Nat) := none
  deriving DecidableEq, Repr

structure Child where
  name : Name
  start : Word
  arg : Word
  result : Option Word := none
  deriving DecidableEq, Repr

/-- Events exported to a resource or thread model. Recursive ownership
changes are local, without a second transfer of the protected resource. -/
inductive Event where
  | newlock (name : Name)
  | acquire (name : Name)
  | release (name : Name)
  | destroy (name : Name)
  | recurse (name : Name)
  | unwind (name : Name)
  | busy (name : Name)
  | fork (child : Name) (start arg : Word)
  | stop (child : Name) (value : Word)
  | join (child : Name) (value : Word)
  | createFailure (code : BitVec 32)
  | allocation (call : Allocator.Call Name) (reply : Allocator.Reply Name)
  | attribute (address : Word)
  | copy (dst src : Word) (n : Nat)
  | fill (dst : Word) (value : BitVec 8) (n : Nat)
  | compare (a b : Word) (n : Nat)
  | length (src : Word) (n : Nat)
  deriving DecidableEq, Repr

def Mutex.take (m : Mutex) (who : Name) : Option (Event × Mutex) :=
  match m.holder with
  | none => some (.acquire m.name, { m with holder := some (who, 0) })
  | some (owner, k) =>
    if m.recursive && owner == who then
      some (.recurse m.name, { m with holder := some (who, k + 1) })
    else none

def Mutex.give (m : Mutex) (who : Name) : Option (Event × Mutex) :=
  match m.holder with
  | none => none
  | some (owner, depth) =>
    if owner ≠ who then none
    else match depth with
      | 0 => some (.release m.name, { m with holder := none })
      | k + 1 => some (.unwind m.name, { m with holder := some (who, k) })

structure World where
  fresh : Name := 1
  locks : Word → Option Mutex := fun _ => none
  attrs : Word → Option Bool := fun _ => none
  children : Word → Option Child := fun _ => none
  heap : Heap := {}

def World.actor (w : World) : Option Word → Option Name
  | none => some 0
  | some handle => do
    let child ← w.children handle
    guard child.result.isNone
    return child.name

/-- Caller supplies evidence for a static initializer or observes successful
pthread_mutex_init. A destroyed address can receive a *new* name. -/
def World.newlock (w : World) (addr : Word) (recursive : Bool) : Option (Event × World) := do
  guard (addr != 0 && (w.locks addr).isNone)
  let m : Mutex := { name := w.fresh, recursive }
  return (.newlock w.fresh, { w with
    fresh := w.fresh + 1
    locks := Silmaril.Machine.RegisterFile.write w.locks addr (some m) })

def World.fork (w : World) (handle start arg : Word) : Option (Event × World) := do
  guard (handle != 0 && start != 0 && (w.children handle).isNone)
  let c : Child := { name := w.fresh, start, arg }
  return (.fork w.fresh start arg, { w with
    fresh := w.fresh + 1
    children := Silmaril.Machine.RegisterFile.write w.children handle (some c) })

/-- A callback result for the *same* generation. A stale completion cannot
stop a new thread that reused the pthread handle. -/
def World.finish (w : World) (handle : Word) (name : Name) (value : Word) : Option (Event × World) := do
  let c ← w.children handle
  guard (name == c.name && c.result.isNone)
  return (.stop name value, { w with children :=
    Silmaril.Machine.RegisterFile.write w.children handle (some { c with result := some value }) })

def World.join (w : World) (who : Name) (handle : Word) (out : Option Word) : Option (Event × World) := do
  let c ← w.children handle
  let value ← c.result
  guard (c.name != who && (out.isNone || out == some value))
  return (.join c.name value, { w with children :=
    Silmaril.Machine.RegisterFile.write w.children handle none })

def World.grant (w : World) (g : Grant w.heap) : Event × World :=
  (.allocation g.call g.reply, { w with fresh := w.fresh + 1, heap := g.after })

end Silmaril.Machine.MachineIR.External
