module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation

open MemoryAssertions (Row)
variable {m : MemoryAssertions.Capture} {c : Capture}

/-- Every carrier pair, including diagonals, has a captured equation; under
common base and span, satisfaction forces its location bit to be true. -/
theorem Linked.allSameLoc (l : Linked m c) (v : Valuation) (sat : Holds v c) (base : Int)
    (shared : CommonSlot v m base) (a b : Nat)
    (ha : a ∈ m.rows.map Row.aid) (hb : b ∈ m.rows.map Row.aid) : v.sameLoc a b = true :=
  sameLocProof l v sat base shared a b ha hb

/-- Both orientations for either read and any write, including the initial
write. This does not select a read-from source. -/
theorem Linked.readWrite (l : Linked m c) (v : Valuation) (sat : Holds v c) (base : Int)
    (shared : CommonSlot v m base) (r w : Row)
    (hr : r ∈ m.rows.filter Row.read) (hw : w ∈ m.rows.filter (! ·.read)) :
    v.sameLoc r.aid w.aid = true ∧ v.sameLoc w.aid r.aid = true :=
  let a := List.mem_map_of_mem (f := Row.aid) (List.mem_of_mem_filter hr)
  let b := List.mem_map_of_mem (f := Row.aid) (List.mem_of_mem_filter hw)
  ⟨l.allSameLoc v sat base shared _ _ a b, l.allSameLoc v sat base shared _ _ b a⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation
