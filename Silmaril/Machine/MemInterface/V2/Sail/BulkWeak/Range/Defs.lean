module

public import Silmaril.Machine.MemInterface.V2.Sail.BulkWeak.Defs
public import Silmaril.SSA.RangeCSL.Thms

/-! # Resource conditions for a protected bulk call -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BulkWeak

open Silmaril.SSA.RangeCSL

variable {V : Type}

/-- Every owned byte, including cells outside the two spans. -/
def domain (h : Heap V) : Region := fun x => ∃ a, h.get x = some a

/-- The two permissions may be witnessed by the same cells on overlap. -/
structure Owns (h : Heap V) (c : Bulk.Call) : Prop where
  dst : Writes h c.dst c.count
  src : ∀ x, c.op.source = some x → Reads h x c.count

end Silmaril.Machine.MemInterface.V2.Sail.BulkWeak
