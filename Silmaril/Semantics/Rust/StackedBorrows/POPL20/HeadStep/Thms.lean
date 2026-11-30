module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.HeadStep.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.HeadStep

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- The copy result is the value read from the heap, with the instrumented value bound. -/
theorem MemoryHeadStep.copy_iff {Body : Type} {before after : State} {base tag ty value}
    {result : HeadExpr Body} :
    MemoryHeadStep before (.copy base tag ty) (.copy base tag ty value) after result ↔
      result = .value value ∧ ValueTagsIncluded value before.nextTag ∧
        ∃ memory, copyRange before.memory base ty.size tag before.calls = some (value, memory) ∧
          after = { before with memory } :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.copy_iff

/-- The write result is poison, and all stored pointer tags must be bounded. -/
theorem MemoryHeadStep.write_iff {Body : Type} {before after : State} {base tag ty value}
    {result : HeadExpr Body} :
    MemoryHeadStep before (.write base tag ty value) (.write base tag ty value) after result ↔
      result = .value [.poison] ∧ ValueTagsIncluded value before.nextTag ∧
        ∃ memory, writeRange before.memory base ty.size tag before.calls value = some memory ∧
          after = { before with memory } :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.write_iff

/-- The free result is poison. The executable operation checks the scalar block and active protectors. -/
theorem MemoryHeadStep.free_iff {Body : Type} {before after : State} {base tag ty} {result : HeadExpr Body} :
    MemoryHeadStep before (.free base tag ty) (.free base tag ty) after result ↔
      result = .value [.poison] ∧
        ∃ memory, freeRange before.memory base ty.size tag before.calls = some memory ∧
          after = { before with memory } :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.free_iff

/-- The retag result is the scalar pointer carrying the tag returned by the instrumented transition. -/
theorem MemoryHeadStep.retag_iff {Body : Type} {before after : State} {base parent tag pointer ty kind}
    {result : HeadExpr Body} :
    MemoryHeadStep before (.retag base parent pointer ty kind) (.retag base parent tag pointer ty kind)
        after result ↔
      result = .value [.ptr base tag] ∧
        ∃ memory counter, retagMemory before.memory before.nextTag before.calls base parent kind pointer ty =
          some (tag, memory, counter) ∧ after = { before with memory, nextTag := counter } :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.retag_iff

/-- A well-formed heap supplies the value-side tag bound required by CopyIS. -/
theorem readMem_tagsIncluded {before : State} {base size value} (wf : before.Wf)
    (read : readMem before.memory.heap base size = some value) :
    ValueTagsIncluded value before.nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.readMem_tagsIncluded wf read

/-- If the operand's tag is bounded, so is the resulting tag. The operand bound is
used for ignored raw and zero-sized retags. -/
theorem MemoryHeadStep.retag_result_included {Body : Type} {before after : State} {base parent tag pointer ty kind}
    {result : HeadExpr Body}
    (step : MemoryHeadStep before (.retag base parent pointer ty kind) (.retag base parent tag pointer ty kind)
      after result) (parentBound : parent.Included before.nextTag) : tag.Included after.nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.retag_result_included step parentBound

/-- All six state fields are preserved by the memory branch of the source's
[`head_step_wf`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_wf.v#L952). -/
theorem MemoryHeadStep.preserves_wf {Body : Type} {before after : State}
    {redex result : HeadExpr Body} {event : HeadEvent}
    (step : MemoryHeadStep before redex event after result) (wf : before.Wf) : after.Wf :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.memoryHeadStep_preserves_wf step wf

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
