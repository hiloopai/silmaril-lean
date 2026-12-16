module

public import Silmaril.Machine.SQLiteCSL.Clients.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Interleaving.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process.Thms

/-! # Concurrent SQLite byte operations with a fixed lifetime and policy -/

@[expose] public section
namespace Silmaril.Machine.SQLiteCSL.Concurrent

open MemInterface.V2.Sail
open Buffer Mixed

/-- Snapshot of the caller's authority, valid while the same lock is held
and the lifetime and permissions of both spans are unchanged. -/
abbrev policy (key t : Nat) (refs : ResourceMix.Tickets) (b : Box) (s : State) :=
  (port key refs).policy t (b.heap,s,())

/-- The byte-by-byte SC backend requires mapped memory, including on writes. -/
def Mapped (b : Box) (c : Bulk.Call) : Prop :=
  Bulk.SC.mapped b.heap.bytes c.dst c.count = true ∧
  ∀ x, c.op.source = some x → Bulk.SC.mapped b.heap.bytes x c.count = true

end Silmaril.Machine.SQLiteCSL.Concurrent
