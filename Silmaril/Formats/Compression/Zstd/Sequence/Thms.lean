module

public import Silmaril.Formats.Compression.Zstd.Sequence.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Complete

/-! # Soundness of Zstandard sequence execution -/

public section

namespace Silmaril.Formats.Compression.Zstd.Sequence

/-- A decoded offset value follows the RFC repeat-offset transition. -/
theorem resolve_sound {offsets next : RepeatOffsets} {literalLength value distance : Nat}
    (success : resolve offsets literalLength value = some (distance, next)) :
    OffsetWire offsets literalLength value distance next :=
  Proofs.Formats.Compression.Zstd.Sequence.resolve_sound success

/-- The actual array copy extends history by exactly the requested number of
    bytes, reading prior history at the checked distance on every step. -/
theorem copy_sound {distance : Nat} (positive : 0 < distance) (count : Nat)
    (data : Array UInt8) (available : distance ≤ data.size) :
    ∃ bytes, (Internal.copy distance positive count data available).toList = data.toList ++ bytes ∧
      bytes.length = count ∧ MatchWire distance data.toList bytes :=
  Proofs.Formats.Compression.Zstd.Sequence.copy_sound positive count data available

/-- Interpret the block output as the command denotation followed by the exact
    unused literal suffix. This also records the output and history bounds. -/
theorem execute_sound {limits : Limits} {history : Array UInt8} {literals : List UInt8}
    {offsets : RepeatOffsets} {commands : List Command} {result : Result}
    (success : execute limits history literals offsets commands = .ok result) :
    ∃ emitted suffix, Runs limits.window commands history.toList literals offsets emitted suffix result.offsets ∧
      suffix = literals.drop (commands.map Command.literalLength).sum ∧
      literals.length = (commands.map Command.literalLength).sum + suffix.length ∧
      result.bytes = emitted ++ suffix ∧
      result.bytes.length = (commands.map Command.outputLength).sum + suffix.length ∧
      result.bytes.length ≤ limits.capacity ∧ history.size ≤ limits.window ∧ result.offsets.Valid :=
  Proofs.Formats.Compression.Zstd.Sequence.execute_sound success

/-- Executing a fixed command list from fixed history, literals and repeat
offsets has at most one result: output, literal suffix and final offsets. -/
theorem Runs.unique {window : Nat} {commands : List Command} {history literals : List UInt8}
    {offsets next next' : RepeatOffsets} {bytes bytes' suffix suffix' : List UInt8}
    (runs : Runs window commands history literals offsets bytes suffix next)
    (runs' : Runs window commands history literals offsets bytes' suffix' next') :
    bytes = bytes' ∧ suffix = suffix' ∧ next = next' :=
  Proofs.Formats.Compression.Zstd.Sequence.Unique.runs_unique runs runs'

/-- Every offset transformation of the relation is resolved. -/
theorem resolve_complete {offsets next : RepeatOffsets} {literalLength value distance : Nat}
    (wire : OffsetWire offsets literalLength value distance next) :
    resolve offsets literalLength value = some (distance, next) :=
  Proofs.Formats.Compression.Zstd.Sequence.Complete.resolve_complete wire

/-- Completeness of bounded execution. Every run of the relation is executed
to exactly its bytes and repeat offsets when the prior history fits the
window, the prior repeat offsets are valid and the output fits the capacity.
Overlapping match copies are included. -/
theorem execute_complete {limits : Limits} {history : Array UInt8} {literals : List UInt8}
    {offsets next : RepeatOffsets} {commands : List Command} {emitted suffix : List UInt8}
    (wire : Runs limits.window commands history.toList literals offsets emitted suffix next)
    (historyFits : history.size ≤ limits.window) (valid : offsets.Valid)
    (outputFits : (emitted ++ suffix).length ≤ limits.capacity) :
    execute limits history literals offsets commands = .ok ⟨emitted ++ suffix, next⟩ :=
  Proofs.Formats.Compression.Zstd.Sequence.Complete.execute_complete wire historyFits valid
    outputFits

/-- A run from valid repeat offsets ends at valid repeat offsets. -/
theorem Runs.next_valid {window : Nat} {commands : List Command}
    {history literals emitted suffix : List UInt8} {offsets next : RepeatOffsets}
    (wire : Runs window commands history literals offsets emitted suffix next)
    (valid : offsets.Valid) : next.Valid :=
  (Proofs.Formats.Compression.Zstd.Sequence.runs_account wire valid).2.2.2

end Silmaril.Formats.Compression.Zstd.Sequence
