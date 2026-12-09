module

public import Silmaril.Formats.Feather.V2.Defs
import Silmaril.Proofs.Formats.Feather.V2.Complete
import Silmaril.Formats.Arrow.FileReader.Thms

public section

/-! Functionality of the uncompressed Feather V2 relation. The proof reuses the
completeness steps of `Complete`, before the aggregate budget check: every
`WholeWire` makes `readIndex`, the block reads and the batch decodes succeed,
and those are functions of the input. No budget hypothesis is needed. -/

namespace Silmaril.Proofs.Formats.Feather.V2.Unique

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Proofs.Formats.Feather.V2.Complete

/-- The reader stages that a witness fixes: the index, and the decoded batches
of its blocks. -/
theorem stages_of_wire {limits : ObservationLimits} {input : KBytes}
    {table : _root_.Silmaril.Formats.Feather.V2.AbstractTable}
    (wire : _root_.Silmaril.Formats.Feather.V2.WholeWire limits input table) :
    ∃ index : Index input, readIndex limits.ipc input = .ok index ∧
      index.footer.fields = table.fields ∧
      ∃ frames, index.readBatches limits.ipc = .ok frames ∧
        frames.mapM (decodeBatch limits) = .ok table.batches := by
  obtain ⟨index, hIndex, hFooter, _⟩ := readIndex_of_wire wire
  have records : _root_.Silmaril.Formats.Feather.V2.RecordsWire limits input index.footer.fields
      (index.footer.blocks.attach.map (·.val)) table.batches := by
    rw [List.attach_map_subtype_val, hFooter]; exact wire.records
  obtain ⟨frames, hFrames, hDecodes, _⟩ :=
    readBatches_of_records index index.footer.blocks.attach table.batches records
  exact ⟨index, hIndex, by rw [hFooter, wire.fieldsExact], frames,
    by simpa [Index.readBatches] using hFrames, hDecodes⟩

theorem rel_unique {limits : ObservationLimits} {input : KBytes}
    {table table' : _root_.Silmaril.Formats.Feather.V2.AbstractTable}
    (rel : _root_.Silmaril.Formats.Feather.V2.Rel limits input table)
    (rel' : _root_.Silmaril.Formats.Feather.V2.Rel limits input table') :
    table = table' := by
  obtain ⟨wire⟩ := rel
  obtain ⟨wire'⟩ := rel'
  obtain ⟨index, hIndex, hFields, frames, hFrames, hDecodes⟩ := stages_of_wire wire
  obtain ⟨index', hIndex', hFields', frames', hFrames', hDecodes'⟩ := stages_of_wire wire'
  rw [hIndex] at hIndex'
  cases hIndex'
  rw [hFrames] at hFrames'
  cases hFrames'
  rw [hDecodes] at hDecodes'
  cases table; cases table'
  simp only at hFields hFields' hDecodes'
  cases hDecodes'
  rw [← hFields, ← hFields']

end Silmaril.Proofs.Formats.Feather.V2.Unique
