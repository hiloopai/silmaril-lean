module

public import Silmaril.Formats.Compression.Zstd.CompressedBlock.Defs
import Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.Thms
import Silmaril.Formats.Compression.Zstd.SequenceDecode.Thms
import Silmaril.Formats.Compression.Zstd.Sequence.Thms

public section

/-! The sequence section of a compressed block, with its execution and
successor state, is determined by the limits, prior state, literals and
section bytes. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.CompressedBlock.Unique

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CompressedBlock

theorem sequenceWire_unique {limits : Limits} {prior : State} {literals : LiteralBlock.Literals}
    {bytes : List UInt8} {result result' : Result}
    (wire : Internal.SequenceWire limits prior literals bytes result)
    (wire' : Internal.SequenceWire limits prior literals bytes result') : result = result' := by
  obtain ⟨resolved, commands, emitted, suffix, offsets, sect, update, payload, _, _, runs,
    output, history⟩ := wire
  obtain ⟨resolved', commands', emitted', suffix', offsets', sect', update', payload', _, _,
    runs', output', history'⟩ := wire'
  have := SequenceTables.Repeat.SectionWire.unique sect sect'
  subst this
  have tables := SequenceTables.Repeat.StateUpdate.unique update update'
  have := SequenceDecode.PayloadWire.unique payload payload'
  subst this
  obtain ⟨rfl, rfl, rfl⟩ := Sequence.Runs.unique runs runs'
  have sameBytes : result.bytes = result'.bytes := output.trans output'.symm
  obtain ⟨b, ⟨t, h⟩⟩ := result
  obtain ⟨b', ⟨t', h'⟩⟩ := result'
  simp only at sameBytes tables history history'
  subst sameBytes tables
  rw [history, history']

end Silmaril.Proofs.Formats.Compression.Zstd.CompressedBlock.Unique
