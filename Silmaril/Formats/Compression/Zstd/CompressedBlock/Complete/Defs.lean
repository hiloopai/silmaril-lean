module

public import Silmaril.Formats.Compression.Zstd.CompressedBlock.Huffman.Defs

/-! # Stage obligations for compressed-block reader completeness

The compressed-block reader runs, in order: the extent check, the literal
section, sequence-table resolution (`SequenceTables.Repeat.resolve`), the
reverse-bitstream payload (`SequenceDecode.readResolved`) and bounded
execution (`Sequence.execute`). Completeness of the literal section
(`LiteralState.read_complete`) and of table resolution
(`SequenceTables.Repeat.resolve_complete`) is proved. The payload and
execution stages are stated here as tasks. Both are proved in
`Complete.Thms` (`payloadComplete`, `executeComplete`), so
`Task.CompressedBlockCompleteBounded` holds (`compressedBlockCompleteBounded`).

The execution stage checks three bounds the block relation does not carry:
the prior history fits the window, the prior repeat offsets are valid, and
the block output fits the execution capacity. `Task.ExecuteComplete` takes
them as premises, and so does `Task.CompressedBlockCompleteBounded`. The
frame relation bounds each block's output by the remaining frame budget, but
the unbounded `CheckedFrame.Huffman.Task.CompressedBlockComplete` quantifies
over every prior state and output size, so it is stronger than these
reductions establish. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Zstd.CompressedBlock

/-- The payload reader accepts every payload of the relation. Proved as
`payloadComplete`. -/
def Task.PayloadComplete : Prop :=
  ∀ (resolved : SequenceTables.Section) (commands : List Sequence.Command),
    SequenceDecode.PayloadWire resolved commands →
    SequenceDecode.readResolved resolved = .ok commands

/-- Bounded execution accepts every run of the relation whose history
fits the window, whose repeat offsets are valid and whose output fits the
capacity. Proved as `executeComplete`. -/
def Task.ExecuteComplete : Prop :=
  ∀ (limits : Sequence.Limits) (history : Array UInt8) (literals : List UInt8)
    (offsets : Sequence.RepeatOffsets) (commands : List Sequence.Command)
    (emitted suffix : List UInt8) (next : Sequence.RepeatOffsets),
    Sequence.Runs limits.window commands history.toList literals offsets emitted suffix next →
    history.size ≤ limits.window → offsets.Valid →
    (emitted ++ suffix).length ≤ limits.capacity →
    Sequence.execute limits history literals offsets commands = .ok ⟨emitted ++ suffix, next⟩

/-- Compressed-block completeness with the execution bounds explicit. Proved
as `compressedBlockCompleteBounded`. -/
def Task.CompressedBlockCompleteBounded (profile : Huffman.TreeDescription.Limits) : Prop :=
  ∀ (limits : Limits) (prior : Huffman.State profile) (body : List UInt8)
    (result : Huffman.Result profile),
    Huffman.BlockWire limits prior body result →
    body.length ≤ limits.inputCapacity →
    result.bytes.length ≤ limits.execution.capacity →
    prior.block.history.recent.size ≤ limits.window →
    prior.block.history.offsets.Valid →
    Huffman.decode limits prior body.length body = .ok result

end Silmaril.Formats.Compression.Zstd.CompressedBlock
