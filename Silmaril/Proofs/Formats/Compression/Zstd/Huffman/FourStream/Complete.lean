module

public import Silmaril.Formats.Compression.Zstd.Huffman.FourStream.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Complete
import Init.Omega

public section

/-! Completeness of the four-stream literal reader over a canonical table. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.Huffman.FourStream.Complete

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.Huffman
open Silmaril.Formats.Compression.Zstd.Huffman.FourStream

theorem chunk_complete {tree : Weights.Tree} {table : SingleStream.Table}
    (layout : SingleStream.TableWire tree table) {chunk : Chunk} {out : List UInt8}
    (wire : ChunkWire table chunk out) :
    SingleStream.Internal.readStream table chunk.symbols chunk.bytes = .ok out := by
  obtain ⟨length, cursor, start, stream⟩ := wire
  rw [← length]
  exact Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Complete.readStream_complete layout
    start stream

theorem decodeChunks_complete {tree : Weights.Tree} {table : SingleStream.Table}
    (layout : SingleStream.TableWire tree table) :
    ∀ {chunks : List Chunk} {outs : List (List UInt8)} (index : Nat),
      ChunksWire table chunks outs → Internal.decodeChunks table index chunks = .ok outs
  | _, _, _, .done => rfl
  | _, _, index, .cons chunk rest => by
    simp only [Internal.decodeChunks, chunk_complete layout chunk,
      decodeChunks_complete layout (index + 1) rest, Except.mapError, bind, Except.bind, pure,
      Except.pure]

/-- The splitter accepts the jump table and extents of the relation, under the
caller's input and output caps. -/
theorem split_complete {limits : Limits} {declared regenerated : Nat} {input : List UInt8}
    {parts : Split} (extents : ExtentsWire declared input parts)
    (counts : CountsWire regenerated parts) (inputCap : declared ≤ limits.inputBytes)
    (outputCap : regenerated ≤ limits.outputSymbols) :
    split limits declared regenerated input = .ok parts := by
  obtain ⟨a0, a1, b0, b1, c0, c1, rfl, l1, l2, l3, l4, positive⟩ := extents
  obtain ⟨six, _, s1, s2, s3, s4⟩ := counts
  have p1 := positive parts.first (by simp [Split.chunks])
  have p2 := positive parts.second (by simp [Split.chunks])
  have p3 := positive parts.third (by simp [Split.chunks])
  have p4 := positive parts.fourth (by simp [Split.chunks])
  have total : (a0 :: a1 :: b0 :: b1 :: c0 :: c1 ::
      (parts.first.bytes ++ parts.second.bytes ++ parts.third.bytes ++ parts.fourth.bytes)).length =
      declared := by
    simp only [List.length_cons, List.length_append]; omega
  unfold split
  rw [ite_eq_right (by omega), ite_eq_right (by rw [← total]; simp),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨⟨x1, n1⟩, ⟨x2, n2⟩, ⟨x3, n3⟩, ⟨x4, n4⟩⟩ := parts
  simp only at l1 l2 l3 s1 s2 s3 s4 ⊢
  rw [← l1, ← l2, ← l3, s1, s2, s3, s4]
  simp [List.append_assoc, List.splitAt_eq]

/-- A four-stream payload of the relation is decoded with its exact output. -/
theorem decodeTable_complete {limits : Limits} {tree : Weights.Tree} {table : SingleStream.Table}
    (layout : SingleStream.TableWire tree table) {declared regenerated : Nat}
    {input out : List UInt8} (wire : DecodedWire table declared regenerated input out)
    (inputCap : declared ≤ limits.inputBytes) (outputCap : regenerated ≤ limits.outputSymbols) :
    decodeTable limits table declared regenerated input = .ok out := by
  obtain ⟨parts, output, extents, counts, chunks, rfl⟩ := wire
  simp only [decodeTable, split_complete extents counts inputCap outputCap,
    decodeChunks_complete layout 1 chunks, bind, Except.bind, Except.map]

end Silmaril.Proofs.Formats.Compression.Zstd.Huffman.FourStream.Complete
