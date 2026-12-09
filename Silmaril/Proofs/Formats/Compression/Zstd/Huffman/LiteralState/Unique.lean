module

public import Silmaril.Formats.Compression.Zstd.Huffman.LiteralState.Defs
import Init.Omega
import Silmaril.Formats.Compression.Zstd.Huffman.SingleStream.Thms
import Silmaril.Formats.Compression.Zstd.ReverseBits.Thms
import Silmaril.Formats.Compression.Zstd.Huffman.TreeDescription.Thms

public section

/-! Determinacy steps for Zstandard literal sections. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.Huffman
open LiteralSection (Header Envelope SizeFormat)

theorem append_split {α : Type} {a a' b b' : List α} (same : a ++ b = a' ++ b')
    (length : a.length = a'.length) : a = a' ∧ b = b' :=
  List.append_inj same length

theorem code_injective {f f' : SizeFormat} (h : f.code = f'.code) : f = f' := by
  cases f <;> cases f' <;> simp_all [SizeFormat.code]

/-- The literal-section envelope (compressed or treeless header, body and
remainder) is determined by its kind and the input. -/
theorem envelope_unique {kind : Nat} {input : List UInt8} {part part' : Envelope}
    (wire : part.Wire kind input) (wire' : part'.Wire kind input) : part = part' := by
  obtain ⟨bytes, split, ⟨first, tail, rfl, _, format, length, regenerated, compressed⟩,
    bodyLength⟩ := wire
  obtain ⟨bytes', split', ⟨first', tail', rfl, _, format', length', regenerated',
    compressed'⟩, bodyLength'⟩ := wire'
  have heads : first = first' := by
    rw [split] at split'; simp only [List.cons_append, List.cons.injEq] at split'; exact split'.1
  subst heads
  have formats := code_injective (format.symm.trans format')
  have prefixes := append_split (split.symm.trans split') (by rw [length, length', formats])
  obtain ⟨headerBytes, rest⟩ := prefixes
  simp only [List.cons.injEq] at headerBytes
  obtain ⟨-, rfl⟩ := headerBytes
  have headers : part.header = part'.header := by
    cases hp : part.header; cases hp' : part'.header
    rw [hp] at formats regenerated compressed; rw [hp'] at formats regenerated' compressed'
    simp only at formats regenerated compressed regenerated' compressed'
    rw [formats] at regenerated compressed
    rw [formats, regenerated, compressed, regenerated', compressed']
  have bodies := append_split rest (by rw [bodyLength, bodyLength', headers])
  cases part; cases part'
  simp only at headers bodies ⊢
  rw [headers, bodies.1, bodies.2]

/-! ## Four-stream layout -/

open FourStream (Chunk Split ExtentsWire CountsWire ChunkWire ChunksWire DecodedWire)

theorem extents_unique {declared : Nat} {input : List UInt8} {parts parts' : Split}
    (wire : ExtentsWire declared input parts) (wire' : ExtentsWire declared input parts') :
    parts.first.bytes = parts'.first.bytes ∧ parts.second.bytes = parts'.second.bytes ∧
      parts.third.bytes = parts'.third.bytes ∧ parts.fourth.bytes = parts'.fourth.bytes := by
  obtain ⟨a0, a1, b0, b1, c0, c1, split, l1, l2, l3, l4, _⟩ := wire
  obtain ⟨a0', a1', b0', b1', c0', c1', split', l1', l2', l3', l4', _⟩ := wire'
  rw [split] at split'
  simp only [List.cons.injEq] at split'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, same⟩ := split'
  simp only [List.append_assoc] at same
  obtain ⟨e1, same⟩ := append_split same (by rw [l1, l1'])
  obtain ⟨e2, same⟩ := append_split same (by rw [l2, l2'])
  obtain ⟨e3, e4⟩ := append_split same (by rw [l3, l3'])
  exact ⟨e1, e2, e3, e4⟩

theorem split_unique {declared regenerated : Nat} {input : List UInt8} {parts parts' : Split}
    (extents : ExtentsWire declared input parts) (counts : CountsWire regenerated parts)
    (extents' : ExtentsWire declared input parts') (counts' : CountsWire regenerated parts') :
    parts = parts' := by
  obtain ⟨e1, e2, e3, e4⟩ := extents_unique extents extents'
  obtain ⟨_, _, s1, s2, s3, s4⟩ := counts
  obtain ⟨_, _, s1', s2', s3', s4'⟩ := counts'
  obtain ⟨⟨b1, n1⟩, ⟨b2, n2⟩, ⟨b3, n3⟩, ⟨b4, n4⟩⟩ := parts
  obtain ⟨⟨b1', n1'⟩, ⟨b2', n2'⟩, ⟨b3', n3'⟩, ⟨b4', n4'⟩⟩ := parts'
  simp only at e1 e2 e3 e4 s1 s2 s3 s4 s1' s2' s3' s4'
  subst e1 e2 e3 e4
  rw [s1, s2, s3, s4, s1', s2', s3', s4']

theorem chunks_unique {table : SingleStream.Table}
    (determinate : LiteralState.Task.ChunkDeterminate table) :
    ∀ {chunks : List Chunk} {out out' : List (List UInt8)},
      ChunksWire table chunks out → ChunksWire table chunks out' → out = out'
  | _, _, _, .done, .done => rfl
  | _, _, _, .cons chunk rest, .cons chunk' rest' => by
    have head := determinate _ _ _ chunk chunk'
    have tail := chunks_unique determinate rest rest'
    subst head tail
    rfl

theorem streams_unique {header : LiteralSection.Header} {table : SingleStream.Table}
    {declared : Nat}
    {input out out' : List UInt8} (determinate : LiteralState.Task.ChunkDeterminate table)
    (wire : LiteralSection.StreamsWire header table declared input out)
    (wire' : LiteralSection.StreamsWire header table declared input out') : out = out' := by
  unfold LiteralSection.StreamsWire at wire wire'
  split at wire
  · rename_i one
    rw [ite_eq_left one] at wire'
    exact determinate _ _ _ wire wire'
  · rename_i four
    rw [ite_eq_right four] at wire'
    obtain ⟨parts, output, extents, counts, chunks, rfl⟩ := wire
    obtain ⟨parts', output', extents', counts', chunks', rfl⟩ := wire'
    have := split_unique extents counts extents' counts'
    subst this
    rw [chunks_unique determinate chunks chunks']

/-! ## Raw and RLE literal prefixes -/

open LiteralBlock (SizeWire LiteralsWire)

theorem sizeWire_cases {bytes : List UInt8} {size : Nat} (wire : SizeWire bytes size) :
    ∃ first, (bytes = [first] ∧ first.toNat / 4 % 2 = 0 ∧ size = first.toNat / 8) ∨
      (∃ second, bytes = [first, second] ∧ first.toNat / 4 % 4 = 1 ∧
        size = first.toNat / 16 + 16 * second.toNat) ∨
      (∃ second third, bytes = [first, second, third] ∧ first.toNat / 4 % 4 = 3 ∧
        size = first.toNat / 16 + 16 * second.toNat + 4096 * third.toNat) := by
  cases wire with
  | short first bit => exact ⟨first, .inl ⟨rfl, bit, rfl⟩⟩
  | medium first second bits => exact ⟨first, .inr (.inl ⟨second, rfl, bits, rfl⟩)⟩
  | long first second third bits => exact ⟨first, .inr (.inr ⟨second, third, rfl, bits, rfl⟩)⟩

/-- A raw/RLE size header, at the front of a fixed byte list, fixes its own
length and the regenerated size. -/
theorem sizeWire_unique {first : UInt8} {tail tail' rest rest' : List UInt8} {size size' : Nat}
    (wire : SizeWire (first :: tail) size) (wire' : SizeWire (first :: tail') size')
    (same : tail ++ rest = tail' ++ rest') : tail = tail' ∧ size = size' ∧ rest = rest' := by
  obtain ⟨f, c⟩ := sizeWire_cases wire
  obtain ⟨f', c'⟩ := sizeWire_cases wire'
  rcases c with ⟨h, bit, rfl⟩ | ⟨s2, h, bits, rfl⟩ | ⟨s2, s3, h, bits, rfl⟩ <;>
    rcases c' with ⟨h', bit', rfl⟩ | ⟨t2, h', bits', rfl⟩ | ⟨t2, t3, h', bits', rfl⟩ <;>
    simp only [List.cons.injEq] at h h' <;> obtain ⟨rfl, rfl⟩ := h <;>
    obtain ⟨rfl, h'⟩ := h' <;> subst h' <;> simp only [List.cons.injEq, List.nil_append,
      List.cons_append] at same ⊢ <;> first | omega | simp_all

theorem literalsWire_cases {input rest : List UInt8} {literals : LiteralBlock.Literals}
    (wire : LiteralsWire input literals rest) :
    ∃ first headerTail, (∃ bytes, first.toNat % 4 = 0 ∧
        SizeWire (first :: headerTail) bytes.length ∧
        input = first :: (headerTail ++ (bytes ++ rest)) ∧ literals = .raw bytes) ∨
      (∃ byte count, first.toNat % 4 = 1 ∧ SizeWire (first :: headerTail) count ∧
        input = first :: (headerTail ++ (byte :: rest)) ∧ literals = .rle count byte) := by
  cases wire with
  | raw kind size => exact ⟨_, _, .inl ⟨_, kind, size, by simp, rfl⟩⟩
  | rle kind size => exact ⟨_, _, .inr ⟨_, _, kind, size, rfl, rfl⟩⟩

/-- A raw or RLE literal section fixes its literals and the remaining bytes. -/
theorem literalsWire_unique {input rest rest' : List UInt8}
    {literals literals' : LiteralBlock.Literals}
    (wire : LiteralsWire input literals rest) (wire' : LiteralsWire input literals' rest') :
    literals = literals' ∧ rest = rest' := by
  obtain ⟨first, tail, c⟩ := literalsWire_cases wire
  obtain ⟨first', tail', c'⟩ := literalsWire_cases wire'
  rcases c with ⟨bytes, kind, size, rfl, rfl⟩ | ⟨byte, count, kind, size, rfl, rfl⟩ <;>
    rcases c' with ⟨bytes', kind', size', same, rfl⟩ | ⟨byte', count', kind', size', same, rfl⟩ <;>
    simp only [List.cons.injEq] at same <;> obtain ⟨rfl, same⟩ := same
  · obtain ⟨rfl, length, same⟩ := sizeWire_unique size size' same
    obtain ⟨rfl, rfl⟩ := append_split same length
    exact ⟨rfl, rfl⟩
  · omega
  · omega
  · obtain ⟨rfl, rfl, same⟩ := sizeWire_unique size size' same
    simp only [List.cons.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, rfl⟩

/-- A raw or RLE literal prefix is determined by the input. -/
theorem prefix_unique {input : List UInt8} {parsed parsed' : LiteralBlock.Prefix}
    (wire : parsed.Wire input) (wire' : parsed'.Wire input) : parsed = parsed' := by
  obtain ⟨literals, bytes, split, consumed⟩ := wire
  obtain ⟨literals', bytes', split', consumed'⟩ := wire'
  obtain ⟨sameLiterals, sameRest⟩ := literalsWire_unique literals literals'
  have lengths : bytes.length = bytes'.length := by
    have := congrArg List.length split; have := congrArg List.length split'
    simp only [List.length_append] at *; rw [sameRest] at *; omega
  obtain ⟨l, c, r⟩ := parsed
  obtain ⟨l', c', r'⟩ := parsed'
  simp only at sameLiterals sameRest consumed consumed'
  subst sameLiterals sameRest consumed consumed'
  rw [lengths]

/-! ## The literal state step -/

theorem plain_kind {input : List UInt8} {parsed : LiteralBlock.Prefix} (wire : parsed.Wire input) :
    ∃ first tail, input = first :: tail ∧ first.toNat % 4 < 2 := by
  obtain ⟨first, headerTail, c⟩ := literalsWire_cases wire.1
  rcases c with ⟨_, kind, _, rfl, _⟩ | ⟨_, _, kind, _, rfl, _⟩
  · exact ⟨_, _, rfl, by omega⟩
  · exact ⟨_, _, rfl, by omega⟩

theorem envelope_kind {kind : Nat} {input : List UInt8} {part : Envelope}
    (wire : part.Wire kind input) :
    ∃ first tail, input = first :: tail ∧ first.toNat % 4 = kind := by
  obtain ⟨bytes, rfl, ⟨first, tail, rfl, isKind, _⟩, _⟩ := wire
  exact ⟨first, _, rfl, isKind⟩

theorem kind_eq {input : List UInt8} {first first' : UInt8} {tail tail' : List UInt8}
    (h : input = first :: tail) (h' : input = first' :: tail') : first = first' := by
  rw [h] at h'; simp only [List.cons.injEq] at h'; exact h'.1

/-- Under determinacy of Huffman stream chunks for checked tables, one literal
section step is determined by its limits, prior state and input. -/
theorem wire_unique {limits : LiteralSection.Limits} {prior : LiteralState.State limits.tree}
    {input : List UInt8} {result result' : LiteralState.Result limits.tree}
    (determinate : LiteralState.Task.CheckedTablesDeterminate limits.tree)
    (wire : LiteralState.Wire limits prior input result)
    (wire' : LiteralState.Wire limits prior input result') : result = result' := by
  cases wire with
  | plain parsed =>
    obtain ⟨f, _, h, k⟩ := plain_kind parsed
    cases wire' with
    | plain parsed' => rw [prefix_unique parsed parsed']
    | newTree part' _ _ _ _ _ =>
      obtain ⟨f', _, h', k'⟩ := envelope_kind part'; rw [kind_eq h h'] at k; omega
    | treeless part' _ _ _ =>
      obtain ⟨f', _, h', k'⟩ := envelope_kind part'; rw [kind_eq h h'] at k; omega
  | newTree part read restLength streams length installed =>
    obtain ⟨f, _, h, k⟩ := envelope_kind part
    cases wire' with
    | plain parsed' =>
      obtain ⟨f', _, h', k'⟩ := plain_kind parsed'; rw [kind_eq h h'] at k; omega
    | newTree part' read' restLength' streams' length' installed' =>
      have parts := envelope_unique part part'
      subst parts
      rw [read] at read'
      simp only [Except.ok.injEq, Prod.mk.injEq] at read'
      obtain ⟨rfl, rfl⟩ := read'
      have outs := streams_unique (determinate _ _ _ read) streams streams'
      subst outs
      rw [LiteralState.State.ext_table (installed.trans installed'.symm)]
    | treeless part' _ _ _ =>
      obtain ⟨f', _, h', k'⟩ := envelope_kind part'; rw [kind_eq h h'] at k; omega
  | treeless part held streams length =>
    obtain ⟨f, _, h, k⟩ := envelope_kind part
    cases wire' with
    | plain parsed' =>
      obtain ⟨f', _, h', k'⟩ := plain_kind parsed'; rw [kind_eq h h'] at k; omega
    | newTree part' _ _ _ _ _ =>
      obtain ⟨f', _, h', k'⟩ := envelope_kind part'; rw [kind_eq h h'] at k; omega
    | treeless part' held' streams' length' =>
      have parts := envelope_unique part part'
      subst parts
      rw [held] at held'
      simp only [Option.some.injEq] at held'
      subst held'
      obtain ⟨body, description, checked⟩ := prior.provenance _ held
      rw [streams_unique (determinate _ _ _ checked) streams streams']

/-! ## Discharging the chunk obligation -/

/-- Over a canonical table, a stream chunk decodes in at most one way. -/
theorem chunkDeterminate_of_table {tree : Weights.Tree} {table : SingleStream.Table}
    (layout : SingleStream.TableWire tree table) : LiteralState.Task.ChunkDeterminate table := by
  intro chunk out out' wire wire'
  obtain ⟨_, cursor, start, stream⟩ := wire
  obtain ⟨_, cursor', start', stream'⟩ := wire'
  have := ReverseBits.StartWire.unique start start'
  subst this
  exact SingleStream.StreamWire.unique_of_table layout stream stream'

/-- Every table that `readTable` can produce decodes chunks in at most one
way. -/
theorem checkedTablesDeterminate (profile : TreeDescription.Limits) :
    LiteralState.Task.CheckedTablesDeterminate profile := by
  intro body description table read
  exact chunkDeterminate_of_table (TreeDescription.readTable_sound read).2.2

end Silmaril.Proofs.Formats.Compression.Zstd.Huffman.LiteralState.Unique
