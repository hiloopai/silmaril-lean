module

public import Silmaril.Machine.SQLite.Session.VacuumInto.Defs
public import Silmaril.Machine.SQLite.Session.Publication.Model.Defs
public import Silmaril.Formats.Sqlite.Locking.Defs

/-! One invocation in a closed two-object store. No external effects. -/
@[expose] public section
namespace Silmaril.Machine.SQLite.Session.VacuumInto.Model

open Silmaril.Formats Silmaril.Formats.Sqlite
open Publication.Model (World Image publisher)
open BTree.Wire.Tree (Limits)

inductive Object where
  | main | target
  deriving DecidableEq, Repr

/-- Initial simulated state. Only the source may have a competing holder.
The optional destination slot is initially absent or contains an empty object. -/
structure Input where
  source : Bytes
  existing : Bool := false
  peer : Locking.Hold := .none
  autocommit : Bool := true

def Input.call (i : Input) : Call Object :=
  ⟨.main, ⟨some "out", .incremental, {pageSize? := some 1024}⟩, i.autocommit, .sqlite⟩

def blank : Image := ⟨ByteArray.empty, 0⟩

def Input.initial (i : Input) : Option Image :=
  if i.existing then some blank else none

def Input.openTarget (i : Input) : World :=
  World.connected "out" (some (i.initial.getD blank))

def Input.opened (i : Input) : Opened Object :=
  ⟨"out", .target, i.initial.map (fun f => (.target, f.bytes.size)), 0, 1⟩

/-- Names refer to slots. There is no operation to rename, link or recycle a slot. -/
def resolve (target : Option Image) (path : String) : Option Object :=
  if path = "src" then some .main else if path = "out" then target.map (fun _ => .target)
  else none

def Input.image (i : Input) (target : Option Image) : Object → Option ByteArray
  | .main => some i.source.data
  | .target => target.map Image.bytes

def Input.store (i : Input) (target : Option Image) : Spec.Vfs.Store Unit :=
  fun _ path => ((resolve target path).bind (i.image target)).map (·.data.toList)

def Input.probe (i : Input) :=
  ((Spec.Vfs.fileSizeOp () "out").fold Spec.Vfs.storeHandler).run (i.store i.openTarget.target)

/-- The two processes on one object. The invocation is process false. -/
def holders (ours peer : Locking.Hold) : Locking.State Bool :=
  fun other => if other then peer else ours

def acquire? (ours peer : Locking.Hold) (req : Locking.Request) : Option Locking.Hold := do
  let (locks, next) ← Locking.step ours req
  if ∀ a ∈ locks, ∀ b ∈ Locking.held peer, a.conflicts b = false then some next else none

def Input.reader? (i : Input) := acquire? .none i.peer .shared

/-- Uncontended destination. The first exclusive request reaches PENDING. -/
def writer? : Option Locking.Hold := do
  let s ← acquire? .none .none .shared
  let r ← acquire? s .none .reserved
  let p ← acquire? r .none .exclusive
  acquire? p .none .exclusive

def Input.publish (i : Input) (bytes : ByteArray) : Publication.Ack × World :=
  (publisher.publish bytes).run i.openTarget

def Input.receipt (i : Input) (bytes : ByteArray) : Receipt Object :=
  let (reply, after) := i.publish bytes
  ⟨.target, i.openTarget.attempt bytes, reply, i.openTarget.target.map Image.bytes,
    after.target.map Image.bytes, after.baseline.map Image.bytes⟩

/-- Intermediate values are tied to the actual protocol calls. -/
structure Success (i : Input) (l : Limits) where
  reader : i.reader? = some .shared
  writer : writer? = some (.exclusive true)
  a : Admitted i.call i.opened
  granted : admit ⟨a.eligible, a.empty⟩ (.granted .main i.source) = .ok a
  c : Candidate a l
  prepared : prepare a l = .ok c
  ok : Installed a c (some (i.receipt c.bytes.data))
  finished : finish a c (some (i.receipt c.bytes.data)) = .ok ok

/-- Successful trace milestones: open, source acquisition, writer entry, acknowledgment.
Neither lock is released in this interval. -/
def Success.host {i : Input} {l : Limits} (s : Success i l) : Host Object :=
  let target := fun t => if t < 3 then i.openTarget.target else (i.publish s.c.bytes.data).2.target
  { prior := i.initial.map (fun f => (.target, f.bytes.size))
    request := i.call.request
    selected := fun _ => .main
    resolve := fun t => resolve (target t)
    image := fun t => i.image (target t)
    shared := fun t k => 1 ≤ t ∧ k = .main ∧ i.reader? = some .shared
    exclusive := fun t k => 2 ≤ t ∧ k = .target ∧ writer? = some (.exclusive true) }

/-- No world means the destination was never opened. -/
abbrev Result (i : Input) (l : Limits) :=
  Except (Stop Object × Option World) (Success i l)

def readSource (i : Input) (l : Limits) (o : Eligible i.call ∧ EmptyDestination i.call i.opened) :
    Result i l :=
  let w := i.openTarget
  if hr : i.reader? = some .shared then
    match ha : admit o (.granted .main i.source) with
    | .error e => .error (e, some w)
    | .ok a =>
      match hc : prepare a l with
      | .error e => .error (e, some w)
      | .ok c =>
        if hw : writer? = some (.exclusive true) then
          match hf : finish a c (some (i.receipt c.bytes.data)) with
          | .error e => .error (e, some (i.publish c.bytes.data).2)
          | .ok ok => .ok ⟨hr, hw, a, ha, c, hc, ok, hf⟩
        else .error (.unconfirmed, some w)
  else
    match admit o (.busy (.present .target 0)) with
    | .error e => .error (e, some w)
    | .ok _ => .error (.unconfirmed, some w)

def run (i : Input) (l : Limits) : Result i l :=
  match preflight i.call with
  | .error e => .error (e, none)
  | .ok eligible =>
    match i.probe.1 with
    | .ok 0 =>
      match checkOpen eligible.down i.opened with
      | .error e => .error (e, some i.openTarget)
      | .ok o => readSource i l o.down
    | _ => .error (.unconfirmed, some i.openTarget)

end Silmaril.Machine.SQLite.Session.VacuumInto.Model
