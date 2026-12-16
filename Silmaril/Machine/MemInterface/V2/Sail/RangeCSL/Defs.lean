module

public import Silmaril.SSA.RangeCSL.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Thms

/-! # Ownership for Sail bulk calls in Neel Krishnaswami's separation algebra -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL

open Silmaril.SSA.RangeCSL

variable {V : Type}

/-- Read and write checks are on one resource. In particular memmove
borrows the overlapping source from the destination's own share. -/
structure OwnsCall (h : Heap V) (c : Bulk.Call) : Prop where
  dst : Writes h c.dst c.count
  src : ∀ a, c.op.source = some a → Reads h a c.count

/-- Total extension of a partial view. Under OwnsCall the fallback is
never copied into the destination. -/
def view (fallback : V) (h : Heap V) (x : Nat) : V :=
  (h.get x).elim fallback (·.fml)

/-- Snapshot from the caller's resource, independent of the frame. -/
def written (fresh : BitVec 8 → V) (c : Bulk.Call) (h : Heap V) (x : Nat) : V :=
  (c.op.input fresh).get (view (fresh 0) h) (x - c.dst)

def after (fresh : BitVec 8 → V) (c : Bulk.Call) (h : Heap V) : Heap V :=
  patch h c.dst c.count (written fresh c h)

/-- Unique successful machine endpoint, using the actual Sail port lens. -/
def endpoint {T S : Type} (p : Bulk.Port T S V) (c : Bulk.Call) (s : S) : S :=
  p.replace s (Bulk.paint (c.op.input p.fresh) c.dst 0 c.count (p.view s))

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL
