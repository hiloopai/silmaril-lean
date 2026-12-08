module

public import Silmaril.Formats.Compression.Zstd.Huffman.FourStream.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.FourStream.Complete
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.FourStream.Contracts

public section

namespace Silmaril.Formats.Compression.Zstd.Huffman.FourStream

/-- Success consumes the declared bytes in wire order, checks all four
    extents, and assigns the RFC regenerated symbol quotas. -/
theorem split_sound {limits : Limits} {declared regenerated : Nat} {input : List UInt8}
    {parts : Split} (success : split limits declared regenerated input = .ok parts) :
    input.length = declared ∧ declared ≤ limits.inputBytes ∧ regenerated ≤ limits.outputSymbols ∧
      ExtentsWire declared input parts ∧ CountsWire regenerated parts :=
  Proofs.Formats.Compression.Zstd.Huffman.FourStream.split_sound success

/-- The fourth quota can be up to three symbols shorter. -/
theorem fourth_bounds {regenerated : Nat} {parts : Split} (wire : CountsWire regenerated parts) :
    parts.fourth.symbols ≤ segmentSize regenerated ∧
      segmentSize regenerated ≤ parts.fourth.symbols + 3 := by
  obtain ⟨_, _, _, _, _, last⟩ := wire
  unfold segmentSize at *
  omega

/-- Reuse a checked table while retaining exact partition, quotas and output. -/
theorem decodeTable_sound {limits : Limits} {table : SingleStream.Table}
    {declared regenerated : Nat} {input out : List UInt8}
    (success : decodeTable limits table declared regenerated input = .ok out) :
    input.length = declared ∧ declared ≤ limits.inputBytes ∧
      out.length = regenerated ∧ regenerated ≤ limits.outputSymbols ∧
      DecodedWire table declared regenerated input out :=
  Proofs.Formats.Compression.Zstd.Huffman.FourStream.decodeTable_sound success

/-- One checked table denotes all four streams. Each stream exhausts its
    own bytes and the joined output has the exact regenerated size. -/
theorem decode_sound {limits : Limits} {treeLimits : DirectWeights.Limits} {tree : DirectWeights.Tree}
    {declared regenerated : Nat} {input out : List UInt8}
    (success : decode limits treeLimits tree declared regenerated input = .ok out) :
    input.length = declared ∧ declared ≤ limits.inputBytes ∧
      out.length = regenerated ∧ regenerated ≤ limits.outputSymbols ∧
      tree.Valid treeLimits ∧ ∃ parts table output, ExtentsWire declared input parts ∧
        CountsWire regenerated parts ∧ SingleStream.TableWire tree table ∧
        ChunksWire table parts.chunks output ∧ out = output.flatten :=
  Proofs.Formats.Compression.Zstd.Huffman.FourStream.decode_sound success

/-- The splitter accepts the jump table and extents of the relation, under the
caller's input and output caps (reader bounds the relation does not
mention). -/
theorem split_complete {limits : Limits} {declared regenerated : Nat} {input : List UInt8}
    {parts : Split} (extents : ExtentsWire declared input parts)
    (counts : CountsWire regenerated parts) (inputCap : declared ≤ limits.inputBytes)
    (outputCap : regenerated ≤ limits.outputSymbols) :
    split limits declared regenerated input = .ok parts :=
  Proofs.Formats.Compression.Zstd.Huffman.FourStream.Complete.split_complete extents counts
    inputCap outputCap

/-- A four-stream payload of the relation, over a table laid out by
`TableWire`, is decoded with its exact output, under the caller's caps. -/
theorem decodeTable_complete {limits : Limits} {tree : Weights.Tree}
    {table : SingleStream.Table} (layout : SingleStream.TableWire tree table)
    {declared regenerated : Nat} {input out : List UInt8}
    (wire : DecodedWire table declared regenerated input out)
    (inputCap : declared ≤ limits.inputBytes) (outputCap : regenerated ≤ limits.outputSymbols) :
    decodeTable limits table declared regenerated input = .ok out :=
  Proofs.Formats.Compression.Zstd.Huffman.FourStream.Complete.decodeTable_complete layout wire
    inputCap outputCap

end Silmaril.Formats.Compression.Zstd.Huffman.FourStream
