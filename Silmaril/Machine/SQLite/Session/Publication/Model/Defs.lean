module

public import Silmaril.Machine.SQLite.Session.Publication.Defs
public import Silmaril.Machine.SQLite.Spec.Vfs.Defs

/-! # Deterministic publication for one successfully opened target

External changes can be supplied between calls. Each call runs without
interference. The stamp models a freshness check, with no clock or inode
semantics. This model has no staging filesystem or recovery protocol.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Publication.Model

structure Image where
  bytes : ByteArray
  stamp : Nat
  deriving DecidableEq

structure World where
  path : String
  baseline : Option Image
  target : Option Image
  writable : Bool := true
  faults : List (Option NotPublished) := []
  revLog : List Observation := []

def World.connected (path : String) (image : Option Image) : World :=
  { path, baseline := image, target := image }

def World.log (s : World) : List Observation := s.revLog.reverse

def World.attempt (s : World) (bytes : ByteArray) : Attempt :=
  ⟨s.path, s.baseline.map Image.bytes, bytes⟩

/-- Consume one script slot per attempt. Guard failures take precedence.
An empty script supplies no further injected faults. -/
def World.reply (s : World) : Ack :=
  if s.target ≠ s.baseline then .refused ⟨"database changed since last snapshot"⟩
  else if !s.writable then .refused ⟨"read-only target"⟩
  else match s.faults.headD none with
    | some e => .refused e
    | none => .installed

def World.fresh (s : World) (bytes : ByteArray) : Image :=
  ⟨bytes, (s.target.map Image.stamp).getD 0 + 1⟩

/-- Only installation changes the file and the connection baseline. -/
def World.finish (s : World) (bytes : ByteArray) (reply : Ack) : World :=
  let image := some (s.fresh bytes)
  { s with
    target := match reply with | .installed => image | .refused _ => s.target
    baseline := match reply with | .installed => image | .refused _ => s.baseline
    faults := s.faults.tail }

/-- Use the same optional call/return instrumentation as an external backend. -/
def publisher : Publisher (StateM World) :=
  let backend : Publisher (StateM World) :=
    ⟨fun bytes s => (s.reply, s.finish bytes s.reply)⟩
  backend.observed (fun s => ((s.path, s.baseline.map Image.bytes), s))
    (fun event => modify fun s => { s with revLog := event :: s.revLog })

/-- Observe the target in a named VFS over an arbitrary background store.
This conversion is only for comparison with byte-file semantics. -/
def World.project {N : Type} [DecidableEq N] (s : World) (name : N)
    (background : Spec.Vfs.Store N) : Spec.Vfs.Store N :=
  background.set name s.path (s.target.map fun i => i.bytes.data.toList)

end Silmaril.Machine.SQLite.Session.Publication.Model
