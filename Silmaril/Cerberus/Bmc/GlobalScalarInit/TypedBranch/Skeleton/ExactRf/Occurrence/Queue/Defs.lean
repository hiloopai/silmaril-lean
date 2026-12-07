module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Occurrence.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.CommonQueue

abbrev Row := Branch.SkeletonV1.Row

def reads (rows : List Row) : List Row := rows.filter (·.kind == .load)
def writes (rows : List Row) : List Row := rows.filter (·.kind == .store)

/-- Cardinalities, in `MemoryModelCommon.gen_all_assertions` order, for the
installed scalar store/load profile. Relation blocks enumerate positive and
negative pairs over all actions; coherence uses the square of the writes.
This profile has no memory-operation rows, and every row has an address. -/
def beforeRvalCounts (parseFromModel : Bool) (rows : List Row) : List Nat :=
  let n := rows.length
  let square := n * n
  let w := (writes rows).length
  (if parseFromModel then [square, square, square] else []) ++ -- addr, data, ctrl
    [square, square, (reads rows).length, w * w, n, 0] ++ -- po, asw, rf, co, co-init, memops
    [n, n, n, n, n, n, n] -- aid, tid, guard, type, addr, addr-max, memord

def rvalSlot (parseFromModel : Bool) (rows : List Row) (aid : Nat) : Option Nat :=
  (reads rows).findIdx? (·.id == aid) |>.map (fun rank => (beforeRvalCounts parseFromModel rows).sum + rank)

/-- The source-order splice, abstract in the expression representation. `rval`
uses the actual allocated operand of each read; irrelevant blocks can remain
opaque lists. `memoryPrefix` precedes Generic Common within `mem_bindings`;
CAT and any later roots belong to `suffix`. -/
def assemble {α : Type} (memoryPrefix : List α) (preceding : List (List α))
    (rows : List Row) (rval : Row → α) (suffix : List α) : List α :=
  memoryPrefix ++ preceding.flatten ++ (reads rows).map rval ++ suffix

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.CommonQueue
