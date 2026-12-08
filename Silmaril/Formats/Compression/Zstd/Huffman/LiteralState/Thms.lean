module

public import Silmaril.Formats.Compression.Zstd.Huffman.LiteralState.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Complete
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique

public section

namespace Silmaril.Formats.Compression.Zstd.Huffman.LiteralState

open LiteralSection (Limits Envelope)

theorem table_checked {profile : TreeDescription.Limits} {state : State profile} {table : SingleStream.Table}
    (available : state.table = some table) :
    ∃ (input : List UInt8) (description : TreeDescription.Prefix), description.Valid profile input ∧ SingleStream.TableWire description.tree table :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.table_checked available

/-- Every accepted section has the exact mode-specific transition, output
    count and extent, within both caller limits. -/
theorem read_sound {limits : Limits} {prior : State limits.tree} {input : List UInt8}
    {result : Result limits.tree} (success : read limits prior input = .ok result) :
    Wire limits prior input result ∧ result.consumed ≤ limits.inputCap ∧
      result.literals.expand.length = result.literals.size ∧ result.literals.size ≤ limits.outputCap :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.read_sound success

theorem consumption_exact {limits : Limits} {prior : State limits.tree} {input : List UInt8}
    {result : Result limits.tree} (wire : Wire limits prior input result) :
    ∃ bytes, input = bytes ++ result.rest ∧ bytes.length = result.consumed :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.consumption_exact wire

theorem suffix_exact {limits : Limits} {prior : State limits.tree} {input : List UInt8}
    {result : Result limits.tree} (wire : Wire limits prior input result) :
    input.drop result.consumed = result.rest := by
  obtain ⟨bytes, shape, count⟩ := consumption_exact wire
  rw [shape, ← count]
  exact List.drop_left

/-- A correctly bounded treeless envelope cannot use an empty dictionary-free state. -/
theorem unavailable_after_reset {limits : Limits} {first : UInt8} {rest : List UInt8} {part : Envelope}
    (kind : first.toNat % 4 = 3) (bounded : Internal.readEnvelope limits first rest = .ok part) :
    read limits (State.empty limits.tree) (first :: rest) = .error .unavailableTable :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.unavailable_after_reset kind bounded

/-- A compressed or treeless literal envelope (header, body, remainder) is
determined by its kind and the input. -/
theorem envelope_unique {kind : Nat} {input : List UInt8} {part part' : Envelope}
    (wire : part.Wire kind input) (wire' : part'.Wire kind input) : part = part' :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique.envelope_unique wire wire'

/-- A raw or RLE literal prefix is determined by the input. -/
theorem plain_unique {input : List UInt8} {parsed parsed' : LiteralBlock.Prefix}
    (wire : parsed.Wire input) (wire' : parsed'.Wire input) : parsed = parsed' :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique.prefix_unique wire wire'

/-- The one- or four-stream layout (jump table, chunk extents and symbol
counts) is determined; only each chunk's Huffman decoding is assumed
determinate. -/
theorem streams_unique {header : LiteralSection.Header} {table : SingleStream.Table}
    {declared : Nat} {input out out' : List UInt8} (determinate : Task.ChunkDeterminate table)
    (wire : LiteralSection.StreamsWire header table declared input out)
    (wire' : LiteralSection.StreamsWire header table declared input out') : out = out' :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique.streams_unique determinate wire
    wire'

/-- Conditional literal-state determinacy: if every checked Huffman table
decodes each stream chunk in at most one way
(`Task.CheckedTablesDeterminate`, open), then one literal-section step is
determined by its limits, prior state and input. The raw/RLE, new-tree and
treeless cases, their headers and envelopes, the tree description
(`readTable` is a function), the stream layout and the successor state are
proved here. -/
theorem Wire.unique_of {limits : Limits} {prior : State limits.tree} {input : List UInt8}
    {result result' : Result limits.tree} (determinate : Task.CheckedTablesDeterminate limits.tree)
    (wire : Wire limits prior input result) (wire' : Wire limits prior input result') :
    result = result' :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique.wire_unique determinate wire wire'

/-- The chunk obligation holds: every table that `readTable` can produce is
laid out canonically (`TableWire`), so its code is prefix-free, and the end
marker fixes each stream's start. -/
theorem Task.checkedTablesDeterminate (profile : TreeDescription.Limits) :
    Task.CheckedTablesDeterminate profile :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique.checkedTablesDeterminate profile

/-- One literal-section step is determined by its limits, prior state and
input. -/
theorem Wire.unique {limits : Limits} {prior : State limits.tree} {input : List UInt8}
    {result result' : Result limits.tree} (wire : Wire limits prior input result)
    (wire' : Wire limits prior input result') : result = result' :=
  Wire.unique_of (Task.checkedTablesDeterminate limits.tree) wire wire'

/-- Completeness of one literal-section step: raw, RLE, new-tree and treeless
sections of the relation are read with the same result. The reader-specific
bounds, which the relation does not mention, are the caps on the consumed
bytes (`inputCap`) and on the regenerated size (`outputCap`). -/
theorem read_complete {limits : Limits} {prior : State limits.tree} {input : List UInt8}
    {result : Result limits.tree} (wire : Wire limits prior input result)
    (inputCap : result.consumed ≤ limits.inputCap)
    (outputCap : result.literals.size ≤ limits.outputCap) :
    read limits prior input = .ok result :=
  Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Complete.read_complete wire inputCap
    outputCap

end Silmaril.Formats.Compression.Zstd.Huffman.LiteralState
