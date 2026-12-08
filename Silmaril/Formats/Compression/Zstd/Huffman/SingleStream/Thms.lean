module

public import Silmaril.Formats.Compression.Zstd.Huffman.SingleStream.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Complete
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Unique

public section

namespace Silmaril.Formats.Compression.Zstd.Huffman.SingleStream

/-- General trees use the same canonical interval placement as direct trees. -/
theorem buildGeneral_sound {limits : Weights.Limits} {tree : Weights.Tree} {table : Table}
    (success : buildGeneral limits tree = .ok table) : Weights.Valid limits tree ∧ TableWire tree table :=
  Proofs.Formats.Compression.Zstd.Huffman.SingleStream.buildGeneral_sound success

/-- Success validates the input weights and assigns exact canonical codes
    in RFC rank order across the complete slot interval. -/
theorem build_sound {limits : DirectWeights.Limits} {tree : DirectWeights.Tree} {table : Table}
    (success : build limits tree = .ok table) : tree.Valid limits ∧ TableWire tree table :=
  Proofs.Formats.Compression.Zstd.Huffman.SingleStream.build_sound success

/-- Nonempty aligned code intervals stay in range and are pairwise disjoint. -/
theorem table_intervals {tree : DirectWeights.Tree} {table : Table} (wire : TableWire tree table) :
    (∀ entry ∈ table.entries, 0 < entry.width ∧ entry.width ≤ table.depth ∧
      entry.finish table.depth ≤ 2 ^ table.depth) ∧
    table.entries.Pairwise (fun left right => left.finish table.depth ≤ right.start table.depth) :=
  Proofs.Formats.Compression.Zstd.Huffman.SingleStream.table_intervals wire

/-- A bounded caller may reuse the same table for independent streams.
    Each success gives the exact symbol count and exhausts its own stream. -/
theorem readStream_sound {table : Table} {expected : Nat} {input out : List UInt8}
    (success : Internal.readStream table expected input = .ok out) :
    out.length = expected ∧ ∃ cursor, ReverseBits.StartWire input cursor ∧
      StreamWire table.entries cursor.bits out :=
  Proofs.Formats.Compression.Zstd.Huffman.SingleStream.readStream_sound success

/-- Accepting a stream accounts for the marker and every payload bit with
    the canonical table, and produces exactly the requested symbol count. -/
theorem decode_sound {limits : Limits} {tree : DirectWeights.Tree} {expected : Nat}
    {input out : List UInt8} (success : decode limits tree expected input = .ok out) :
    input.length ≤ limits.inputBytes ∧ out.length = expected ∧ expected ≤ limits.outputSymbols ∧
    tree.Valid limits.tree ∧
    ∃ table cursor, TableWire tree table ∧ ReverseBits.StartWire input cursor ∧
      StreamWire table.entries cursor.bits out :=
  Proofs.Formats.Compression.Zstd.Huffman.SingleStream.decode_sound success

/-- Over a table laid out by `TableWire`, a bit string decodes to at most one
symbol sequence: the left-aligned code intervals are disjoint, so the code is
prefix-free. -/
theorem StreamWire.unique_of_table {tree : Weights.Tree} {table : Table}
    (layout : TableWire tree table)
    {bits : List Bit} {out out' : List UInt8} (wire : StreamWire table.entries bits out)
    (wire' : StreamWire table.entries bits out') : out = out' :=
  Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Unique.stream_unique
    (Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Unique.canonical_of_table layout)
    wire wire'

/-- Over a table laid out by `TableWire`, a stream of the relation is read
with its exact output: the end marker is found, and at each step the symbol
reader's first matching entry is the wire's entry, by prefix-freeness. -/
theorem readStream_complete {tree : Weights.Tree} {table : Table}
    (layout : TableWire tree table) {input out : List UInt8} {cursor : ReverseBits.Cursor}
    (start : ReverseBits.StartWire input cursor)
    (stream : StreamWire table.entries cursor.bits out) :
    Internal.readStream table out.length input = .ok out :=
  Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Complete.readStream_complete layout start
    stream

end Silmaril.Formats.Compression.Zstd.Huffman.SingleStream
