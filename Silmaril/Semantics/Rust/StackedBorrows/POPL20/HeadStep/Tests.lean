module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Memory.Thms
meta import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Defs

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

private def ty : PointeeType := .fixedSize 1
private def base : Location := (State.initial.allocate ty).1
private def allocated : State := (State.initial.allocate ty).2.2

-- The synchronized copy returns exactly the allocated poison and preserves state well-formedness.
#guard decide ((copyRange allocated.memory base 1 (.tagged 0) allocated.calls).map Prod.fst = some [.poison])

example {memory : Memory}
    (copy : copyRange allocated.memory base ty.size (.tagged 0) allocated.calls = some ([.poison], memory)) :
    ∃ after, after.Wf ∧ MemoryHeadStep (Body := Unit) allocated (.copy base (.tagged 0) ty)
    (.copy base (.tagged 0) ty [.poison]) after (.value [.poison]) := by
  have allocation : LifecycleStep State.initial (.alloc base (.tagged 0) ty) allocated :=
    .alloc ty _ (initializeAllocation_cells _ _ _ _)
  have wf := allocation.preserves_wf State.initial_wf
  let after := { allocated with memory }
  have step : MemoryHeadStep (Body := Unit) allocated (.copy base (.tagged 0) ty)
      (.copy base (.tagged 0) ty [.poison]) after (.value [.poison]) :=
    MemoryHeadStep.copy_iff.mpr
      ⟨rfl, readMem_tagsIncluded wf (copyRange_eq_some_iff.mp copy).1, memory, copy, rfl⟩
  exact ⟨after, step.preserves_wf wf, step⟩

-- The scalar and borrow write operations accept this value, but WriteIS rejects its future tag.
private def futurePointer : Value := [.ptr base (.tagged 1)]
#guard (writeRange allocated.memory base 1 (.tagged 0) allocated.calls futurePointer).isSome

example (after : State) (result : HeadExpr Unit) :
    ¬MemoryHeadStep allocated (.write base (.tagged 0) ty futurePointer)
      (.write base (.tagged 0) ty futurePointer) after result := by
  intro step
  have bound := (MemoryHeadStep.write_iff.mp step).2.1 base (.tagged 1) (by simp [futurePointer])
  exact (Nat.lt_irrefl 1) bound

-- An ignored raw pointer still needs an active call head.
example (after : State) (result : HeadExpr Unit) :
    ¬MemoryHeadStep { State.initial with calls := [] }
      (.retag base .untagged (.raw false) ty .default)
      (.retag base .untagged .untagged (.raw false) ty .default) after result := by
  intro step
  cases step with
  | retag top _ => cases top

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
