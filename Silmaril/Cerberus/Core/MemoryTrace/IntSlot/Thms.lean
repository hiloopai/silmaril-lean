module

public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Defs
import Silmaril.Proofs.Cerberus.Core.MemoryTrace.IntSlot

public section

namespace Silmaril.Cerberus.Core.MemoryTrace.IntSlot

open Dynamics Mem.Concrete

variable {file : Program} {labels : Labels} {id addr old : Int}

/-- The ready load or store supplies a real memory step with the given
caller stack, and establishes the next slot footprint. -/
theorem Op.step (op : Op) (ann : List Annot) (k : List Frame) {m : Mem.Concrete.State}
    (h : InitializedInt.Holds m id addr old) :
    ∃ m', Step file labels false ((op.ready id addr ann k).at m) (some op.label)
      ((op.returned old addr k).at m') ∧ InitializedInt.Holds m' id addr (op.next old) :=
  primitive op ann k h

/-- Replay a finite active plan from the initial signed-int slot. Every Raw
primitive establishes the next footprint, reads the current specified value,
and passes its actual result and access annotation to the continuation. -/
theorem replay {a b : Cursor} {ops : List Op} (p : Plan file labels id addr a ops b)
    {m : Mem.Concrete.State} (h : InitializedInt.Holds m id addr old) :
    ∃ m', Replay file labels id addr (a.at m) old ops (readValues old ops) (b.at m') (finalValue old ops) ∧
      Run file labels (a.at m) (ops.map Op.label) (b.at m') ∧
      InitializedInt.Holds m' id addr (finalValue old ops) :=
  replayProof p h

theorem finalValue_eq_latest (old : Int) (ops : List Op) :
    finalValue old ops = (latestWrite ops).getD old := latestProof old ops

/-- In a split at any read occurrence, its observation is the last active
write of the preceding prefix (or the specified initialized value). -/
theorem readValues_at_read (old : Int) (xs ys : List Op) :
    readValues old (xs ++ .read :: ys) = readValues old xs ++
      ((latestWrite xs).getD old :: readValues ((latestWrite xs).getD old) ys) := by
  rw [observationsAppend, finalValue_eq_latest]
  rfl

end Silmaril.Cerberus.Core.MemoryTrace.IntSlot
