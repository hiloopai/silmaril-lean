module

public import Silmaril.Machine.SQLiteCSL.Buffer.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Heap.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Execution.Thms

/-! # Checked SQLite copies over the guarded SC arena -/

@[expose] public section
namespace Silmaril.Machine.SQLiteCSL.Mixed

open Silmaril.Machine.MemInterface.V2.Sail
open Buffer

abbrev State := SQLiteMutex.State Nat
abbrev Joint := Alloc.Heap × State × Unit
abbrev Bytes := Silmaril.SSA.RangeCSL.Heap (Option (BitVec 8))

/-- One installed locking mutex, no pinned allocations. -/
abbrev guard (key : Nat) := ResourceMix.sqliteGuard (T := Nat) key
abbrev port (key : Nat) (refs : ResourceMix.Tickets) := ResourceMix.port (guard key) refs

/-- Include the reference, its numeric address and the mode-specific check.
Even a zero-length call needs a representable address. -/
def Live (h : Alloc.Heap) (p : Alloc.Ptr) (mode : Alloc.Mode) (x n : Nat) : Prop :=
  ∃ r b, p = some r ∧ r.address = x ∧ x < 2^64 ∧ x+n ≤ 2^64 ∧ h.check r mode n = .ok b

structure Domain (h : Alloc.Heap) (refs : ResourceMix.Tickets) (c : Bulk.Call) : Prop where
  dst : Live h refs.dst .write c.dst c.count
  src : ∀ x, c.op.source = some x → Live h refs.src .read x c.count
  separate : ∀ x, c.op = .memcpy x → Bulk.disjoint c.dst x c.count = true

/-- The mutex and table are kept by the lens. -/
def result (b : Box) (c : Bulk.Call) : Box :=
  { b with heap := { b.heap with
    bytes := Bulk.paint (c.op.input some) c.dst 0 c.count b.heap.bytes } }

/-- Use the guarded handler's result. Only successful completions are
admitted by the client. In-domain calls never block. -/
def copy (key t : Nat) (refs : ResourceMix.Tickets) (c : Bulk.Call) : Action Unit :=
  fun s b _ =>
    match (port key refs).spec t c (b.heap, s, ()) with
    | some (.ok _, u) => some { b with heap := u.1 }
    | _ => none

/-- The client frame is part of the arena. The outer process frame
can additionally own other arenas and depth tickets. -/
def Framed (b : Box) (c : Bulk.Call) (h f w : Bytes) (u : Box) : Prop :=
  u = result b c ∧
  _root_.SSA.SepAlg.Join (RangeCSL.after some c h) f (RangeCSL.after some c w) ∧
  Silmaril.SSA.RangeCSL.Agrees (RangeCSL.after some c w) u.heap.bytes

end Silmaril.Machine.SQLiteCSL.Mixed
