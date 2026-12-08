module

public import Silmaril.Formats.Compression.Zstd.CompressedBlock.Complete.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.CompressedBlock.Complete

/-! # Compressed-block reader completeness, reduced to two open tasks

Literal-section completeness (`LiteralState.read_complete`) and
sequence-table resolution completeness (`SequenceTables.Repeat.resolve_complete`,
covering predefined, RLE, transmitted and repeat modes) are proved. The
payload and execution stages remain the open `Task.PayloadComplete` and
`Task.ExecuteComplete`. -/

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

end Silmaril.Formats.Compression.Zstd.CompressedBlock
