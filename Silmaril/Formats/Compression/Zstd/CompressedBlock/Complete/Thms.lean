module

public import Silmaril.Formats.Compression.Zstd.CompressedBlock.Complete.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.CompressedBlock.Complete
import Silmaril.Formats.Compression.Zstd.SequenceDecode.Thms
import Silmaril.Formats.Compression.Zstd.Sequence.Thms

/-! # Compressed-block reader completeness, reduced to two open tasks

Literal-section completeness (`LiteralState.read_complete`) and
sequence-table resolution completeness (`SequenceTables.Repeat.resolve_complete`,
covering predefined, RLE, transmitted and repeat modes) are proved. So is the
payload stage: `payloadComplete` proves `Task.PayloadComplete` from
`SequenceDecode.readResolved_complete`. So is the execution stage:
`executeComplete` proves `Task.ExecuteComplete` from
`Sequence.execute_complete`. Hence `compressedBlockCompleteBounded` holds
outright. Its execution bounds stay explicit premises. -/

public section

namespace Silmaril.Formats.Compression.Zstd.CompressedBlock

theorem execute_complete_of (payload : Task.PayloadComplete) (execute : Task.ExecuteComplete)
    {limits : Limits} {prior : State} {literals : LiteralBlock.Literals}
    {sequenceBytes : List UInt8} {result : Result}
    (wire : Internal.SequenceWire limits prior literals sequenceBytes result)
    (inputFits : sequenceBytes.length ≤ limits.inputCapacity)
    (outputFits : result.bytes.length ≤ limits.execution.capacity)
    (historyFits : prior.history.recent.size ≤ limits.window)
    (offsetsValid : prior.history.offsets.Valid) :
    Internal.execute limits prior literals sequenceBytes = .ok result :=
  Proofs.Formats.Compression.Zstd.CompressedBlock.Complete.execute_complete_of payload execute
    wire inputFits outputFits historyFits offsetsValid

theorem compressedBlockCompleteBounded_of (payload : Task.PayloadComplete)
    (execute : Task.ExecuteComplete) (profile : Huffman.TreeDescription.Limits) :
    Task.CompressedBlockCompleteBounded profile :=
  Proofs.Formats.Compression.Zstd.CompressedBlock.Complete.compressedBlockCompleteBounded_of
    payload execute profile

/-- The payload task holds: the resolved reader is complete. -/
theorem payloadComplete : Task.PayloadComplete :=
  fun _ _ wire => SequenceDecode.readResolved_complete wire

/-- Compressed-block completeness with explicit execution bounds, from the
execution task alone. -/
theorem compressedBlockCompleteBounded_of_execute (execute : Task.ExecuteComplete)
    (profile : Huffman.TreeDescription.Limits) : Task.CompressedBlockCompleteBounded profile :=
  compressedBlockCompleteBounded_of payloadComplete execute profile

/-- The execution task holds: bounded execution is complete. -/
theorem executeComplete : Task.ExecuteComplete :=
  fun _ _ _ _ _ _ _ _ wire historyFits valid outputFits =>
    Sequence.execute_complete wire historyFits valid outputFits

/-- The compressed-block reader accepts every block of the relation whose body
fits the input capacity and whose output fits the execution capacity, from a
prior state whose history fits the window and whose repeat offsets are valid,
and returns that block's result. -/
theorem compressedBlockCompleteBounded (profile : Huffman.TreeDescription.Limits) :
    Task.CompressedBlockCompleteBounded profile :=
  compressedBlockCompleteBounded_of_execute executeComplete profile

end Silmaril.Formats.Compression.Zstd.CompressedBlock
