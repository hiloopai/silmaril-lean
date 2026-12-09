module

public import Silmaril.Machine.SqliteVfs.Defs

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SqliteVfs

/-! # Typed VFS operations with parametric names

A finite free operation tree over VFS operations, parametric in a VFS name type `N`
fixed at session boundary. The fold interprets any program in an arbitrary monad via
a handler, and name transport is functorial.

Reuses `Silmaril.Machine.SqliteVfs.{Bytes, ReadReply, Error, overwrite, readBacking}`. -/

/-- A VFS operation on a named virtual file system.
    `N` is the type of VFS names, fixed at session boundary. -/
inductive Op (N : Type) where
  | read (name : N) (path : String) (offset count : Nat)
  | write (name : N) (path : String) (offset : Nat) (data : Bytes)
  | fileSize (name : N) (path : String)

/-- The response type of each operation, reusing the SqliteVfs types.
    Read yields `ReadReply`; write and fileSize yield `Except Error _`. -/
def Op.Resp {N : Type} : Op N → Type
  | .read .. => ReadReply
  | .write .. => Except Error Unit
  | .fileSize .. => Except Error Nat

/-- Extract the VFS name from an operation. -/
def Op.vfsName {N : Type} : Op N → N
  | .read n .. => n
  | .write n .. => n
  | .fileSize n .. => n

/-- Transport an operation across a name mapping. Response types are preserved
    definitionally: `(o.mapName f).Resp = o.Resp` holds by reduction. -/
def Op.mapName {N N' : Type} (f : N → N') : Op N → Op N'
  | .read n p o c => .read (f n) p o c
  | .write n p o d => .write (f n) p o d
  | .fileSize n p => .fileSize (f n) p

/-- The path component of an operation. -/
def Op.path {N : Type} : Op N → String
  | .read _ p .. => p
  | .write _ p .. => p
  | .fileSize _ p => p

/-! ## The free operation tree -/

/-- A finite free operation tree over named VFS operations.
    `pure` returns a value; `op` performs one operation and continues
    with its response. -/
inductive Free (N : Type) (α : Type) where
  | pure (val : α)
  | op (o : Op N) (k : o.Resp → Free N α)

namespace Free

variable {N N' : Type} {α β : Type}

/-- Sequencing of free trees. -/
def bind : Free N α → (α → Free N β) → Free N β
  | .pure a, f => f a
  | .op o k, f => .op o (fun r => (k r).bind f)

/-- Map a function over the result of a free tree. -/
def map (f : α → β) : Free N α → Free N β
  | .pure a => .pure (f a)
  | .op o k => .op o (fun r => (k r).map f)

instance : Monad (Free N) where
  pure := Free.pure
  bind := Free.bind

/-- Transport a free tree across a name mapping. Each constructor is matched
    so that the response types reduce and no cast is needed. -/
def mapName (f : N → N') : Free N α → Free N' α
  | .pure a => .pure a
  | .op (.read n p off cnt) k => .op (.read (f n) p off cnt) (fun r => (k r).mapName f)
  | .op (.write n p off d) k => .op (.write (f n) p off d) (fun r => (k r).mapName f)
  | .op (.fileSize n p) k => .op (.fileSize (f n) p) (fun r => (k r).mapName f)

/-- Fold a free tree into an arbitrary monad via a handler. -/
def fold {m : Type → Type} [Monad m] (handler : (o : Op N) → m o.Resp) :
    Free N α → m α
  | .pure a => Pure.pure a
  | .op o k => handler o >>= fun r => (k r).fold handler

end Free

/-- Lift a handler across a name mapping.
    `fun o => handler (o.mapName f)` is not directly well-typed because
    `(o.mapName f).Resp` does not reduce to `o.Resp` on a variable `o`.
    This definition matches each constructor so the response types reduce. -/
def liftHandler {N N' : Type} {m : Type → Type} [Monad m]
    (f : N → N') (handler : (o : Op N') → m o.Resp) : (o : Op N) → m o.Resp
  | .read n pa off cnt => handler (.read (f n) pa off cnt)
  | .write n pa off d => handler (.write (f n) pa off d)
  | .fileSize n pa => handler (.fileSize (f n) pa)

/-! ## The byte-file state model -/

/-- Per-name file store. Each mounted VFS name maps paths to optional byte files.
    `Store N` ≅ `N → String → Option Bytes`. -/
def Store (N : Type) := N → String → Option Bytes

namespace Store

variable {N N' : Type}

/-- Empty file store: no files anywhere. -/
def empty : Store N := fun _ _ => none

/-- Look up a file. -/
def get (s : Store N) (name : N) (path : String) : Option Bytes :=
  s name path

/-- Update a specific file in a named VFS. -/
def set [DecidableEq N] (s : Store N)
    (name : N) (path : String) (file : Option Bytes) : Store N :=
  fun n p => if n = name ∧ p = path then file else s n p

/-- Pull a store back along a name function. If `s' : Store N'`, then
    `pullback f s'` is a `Store N` that looks up `f n` in `s'`. -/
def pullback (f : N → N') (s : Store N') : Store N :=
  fun n p => s (f n) p

/-- Stores correspond along `f` when `s' (f n) p = s n p` for every `n` and `p`. -/
def Corresponds (f : N → N') (s : Store N) (s' : Store N') : Prop :=
  ∀ (n : N) (p : String), s' (f n) p = s n p

end Store

/-! ## Store-backed handler -/

/-- Interpret a read against a byte file. -/
def readFile (file : Bytes) (offset count : Nat) : ReadReply :=
  readBacking file offset count

/-- Interpret a write against a byte file (overwrite at offset). -/
def writeFile (file : Bytes) (offset : Nat) (data : Bytes) : Bytes :=
  overwrite file offset data

/-- A step function interpreting operations against a Store.
    Returns the response and the updated store. -/
def storeStep {N : Type} [DecidableEq N] (s : Store N) : (o : Op N) → o.Resp × Store N
  | .read name path offset count =>
    match s name path with
    | none => (.error .invalidHandle, s)
    | some file => (readFile file offset count, s)
  | .write name path offset data =>
    match s name path with
    | none => (.error .invalidHandle, s)
    | some file => (.ok (), s.set name path (some (writeFile file offset data)))
  | .fileSize name path =>
    match s name path with
    | none => (.error .invalidHandle, s)
    | some file => (.ok file.length, s)

/-- The store handler wrapped for StateM, suitable for `Free.fold`. -/
def storeHandler {N : Type} [DecidableEq N] (o : Op N) : StateM (Store N) o.Resp :=
  fun s => storeStep s o

/-! ## Abstract VFS capability

The `MonadVfs` typeclass provides a thin data-plane capability covering
**read**, **write**, and **fileSize** — the operations modelled by `Op`.

It does **not** cover lifecycle operations (`openFile`, `close`, `truncate`
from `SqliteVfs.Request`) or host-level semantics (sync, locking, journal
modes). Those remain in `Silmaril.Machine.SqliteVfs.Handler` and its
backing-state laws. -/

/-- Data-plane VFS capability: perform a read, write, or fileSize operation
    in an arbitrary effect `m`. Instantiate with `Free` for syntax or with
    `StateM (Store N)` for a pure-state interpreter. -/
class MonadVfs (N : Type) (m : Type → Type) where
  perform : (op : Op N) → m op.Resp

/-- In the free monad, `perform` lifts an operation to a one-step tree. -/
instance {N : Type} : MonadVfs N (Free N) where
  perform op := .op op .pure

/-- Against a byte-file store, `perform` delegates to `storeHandler`. -/
instance {N : Type} [DecidableEq N] : MonadVfs N (StateM (Store N)) where
  perform := storeHandler

/-! ### Convenience methods -/

/-- Read a file through the VFS capability. -/
def vfsRead {N : Type} {m : Type → Type} [Monad m] [MonadVfs N m]
    (name : N) (path : String) (offset count : Nat) : m ReadReply :=
  MonadVfs.perform (.read name path offset count)

/-- Write to a file through the VFS capability. -/
def vfsWrite {N : Type} {m : Type → Type} [Monad m] [MonadVfs N m]
    (name : N) (path : String) (offset : Nat) (data : Bytes) : m (Except Error Unit) :=
  MonadVfs.perform (.write name path offset data)

/-- Query a file's size through the VFS capability. -/
def vfsFileSize {N : Type} {m : Type → Type} [Monad m] [MonadVfs N m]
    (name : N) (path : String) : m (Except Error Nat) :=
  MonadVfs.perform (.fileSize name path)

/-! ## Example operations -/

/-- Lift a single read to the free monad. -/
def readOp {N : Type} (name : N) (path : String) (offset count : Nat) : Free N ReadReply :=
  .op (.read name path offset count) .pure

/-- Lift a single write to the free monad. -/
def writeOp {N : Type} (name : N) (path : String) (offset : Nat) (data : Bytes) :
    Free N (Except Error Unit) :=
  .op (.write name path offset data) .pure

/-- Lift a single fileSize to the free monad. -/
def fileSizeOp {N : Type} (name : N) (path : String) : Free N (Except Error Nat) :=
  .op (.fileSize name path) .pure

/-- Example: write data at offset 0, then read it back (concrete Free tree). -/
def writeRead {N : Type} (name : N) (path : String) (data : Bytes) : Free N ReadReply :=
  .op (.write name path 0 data) fun
    | .ok () => .op (.read name path 0 data.length) .pure
    | .error _ => .pure (.error .ioWrite)

/-- Effect-polymorphic write-then-read: works in any monad with a VFS capability.
    Uses only data-plane operations (write, read); no lifecycle or sync. -/
def writeReadPoly {N : Type} {m : Type → Type} [Monad m] [MonadVfs N m]
    (name : N) (path : String) (data : Bytes) : m ReadReply := do
  let r ← vfsWrite name path 0 data
  match r with
  | .ok () => vfsRead name path 0 data.length
  | .error _ => pure (.error .ioWrite)

/-! ## Program-level simulation -/

/-- Result-and-store simulation: the two computations return the same value
    and their final stores correspond along `f`. -/
def SimResult {N N' α : Type} (f : N → N') (a : α × Store N) (b : α × Store N') : Prop :=
  b.1 = a.1 ∧ Store.Corresponds f a.2 b.2

end Silmaril.Machine.SQLite.Spec.Vfs
