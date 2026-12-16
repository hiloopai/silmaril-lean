module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Calloc.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ResourceMix.Shares

/-! # Acquiring and retiring byte shares over live allocation capacities -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL

open Silmaril.SSA.RangeCSL (Agrees In slice whole patch)
open _root_.SSA.SepAlg (Join)
open Alloc (Layout Block Heap)
open Silmaril.X86.MemoryModel.Tso (Mem)

variable {s : Heap} {a : Layout} {n : Nat} {f w : Shares}

/-- The old frame is automatically absent from a fresh allocation.
Even uninitialized bytes have an owned cell with payload `none`. -/
theorem install (data : Mem) (room : s.table.room a n) (support : Supported f s)
    (agree : Agrees f s.bytes) :
    let u := s.install a n data
    let z := patch f a.base a.capacity u.bytes
    Join (slice whole a.base a.capacity u.bytes) f z ∧ Supported z u ∧ Agrees z u.bytes :=
  Proofs.install data room support agree

/-- Release consumes exclusive ownership of the entire capacity.
Authority to release is checked by the allocator independently. -/
theorem release {b : Block} {r : Alloc.Ref} (valid : s.table.Valid)
    (checked : s.check r .release 0 = .ok b) (j : Join (slice whole b.base b.capacity s.bytes) f w)
    (support : Supported f s) (agree : Agrees w s.bytes) :
    let u := (Alloc.release s (some r)).2
    Supported f u ∧ Agrees f u.bytes := by
  simp only [Alloc.release, checked]
  exact Proofs.retire valid (Alloc.checked_live checked).1 j support agree

/-- The concrete two-call endpoint from `Calloc.success_path` admits the
new whole share beside any agreeing frame supported by the old table. -/
theorem calloc_frame {p : Alloc.Policy} {c : Alloc.Choice} {args : Alloc.ArraySize} {r : Alloc.Ref}
    (ok : (Alloc.calloc p s c args).1 = .ok (some r)) (support : Supported f s)
    (agree : Agrees f s.bytes) :
    let cap := (p.select (Alloc.scaled args) c).layout.capacity
    let u := (Alloc.calloc p s c args).2
    let z := patch f r.base cap u.bytes
    Join (slice whole r.base cap u.bytes) f z ∧ Supported z u ∧ Agrees z u.bytes :=
  Proofs.calloc_frame ok support agree

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.CSL
