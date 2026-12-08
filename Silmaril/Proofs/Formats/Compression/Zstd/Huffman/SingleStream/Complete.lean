module

public import Silmaril.Formats.Compression.Zstd.Huffman.SingleStream.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Complete
import Silmaril.Formats.Compression.Zstd.ReverseBits.Thms
import Init.Omega

public section

/-! Completeness of one Huffman stream over a canonical table. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Complete

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.Huffman.SingleStream
open Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Unique
  (Canonical prefix_step canonical_of_table)
open ReverseBits (Cursor)

/-- On a canonical table, the symbol reader finds the entry whose code
starts the unread bits. Entries tried earlier either do not fit or do not
match: a matching one is the same entry, by prefix-freeness. -/
private theorem readSymbol_complete {depth : Nat} {entries : List Entry}
    (canonical : Canonical depth entries) {entry : Entry} {field tail : List Bit}
    {cursor : Cursor} (bits : cursor.bits = field ++ tail) (length : field.length = entry.width)
    (value : Bit.bitsToNatMSB field = entry.code) :
    ∀ (candidates : List Entry), (∀ e ∈ candidates, e ∈ entries) → entry ∈ candidates →
      ∃ rest, Internal.readSymbol cursor candidates = some (entry.symbol.toUInt8, rest) ∧
        rest.bits = tail
  | [], _, member => by simp at member
  | candidate :: candidates, inEntries, member => by
    have entryMember := inEntries entry member
    have candidateMember := inEntries candidate List.mem_cons_self
    have later : candidate ≠ entry → entry ∈ candidates := fun differ => by
      rcases List.mem_cons.mp member with h | h
      · exact absurd h.symm differ
      · exact h
    have recurse := fun (differ : candidate ≠ entry) =>
      readSymbol_complete canonical bits length value candidates
        (fun e m => inEntries e (List.mem_cons_of_mem _ m)) (later differ)
    simp only [Internal.readSymbol]
    cases hRead : ReverseBits.read candidate.width cursor with
    | none =>
      have differ : candidate ≠ entry := by
        rintro rfl
        obtain ⟨rest, h, _⟩ :=
          Proofs.Formats.Compression.Zstd.ReverseBits.Complete.read_complete bits
        rw [length] at h; rw [h] at hRead; cases hRead
      exact recurse differ
    | some result =>
      obtain ⟨found, rest⟩ := result
      obtain ⟨field', split, length', rfl, _, _⟩ := ReverseBits.read_sound hRead
      rw [bits] at split
      simp only
      split
      · rename_i agree
        obtain ⟨rfl, tails⟩ := prefix_step canonical entryMember candidateMember length value
          length' agree split
        exact ⟨rest, rfl, tails.symm⟩
      · rename_i disagree
        apply recurse
        rintro rfl
        obtain ⟨rest', h, _⟩ :=
          Proofs.Formats.Compression.Zstd.ReverseBits.Complete.read_complete bits
        rw [length] at h; rw [h] at hRead
        simp only [Option.some.injEq, Prod.mk.injEq] at hRead
        exact disagree (hRead.1 ▸ value)

private theorem readSymbols_complete {depth : Nat} {entries : List Entry}
    (canonical : Canonical depth entries) :
    ∀ {bits : List Bit} {out : List UInt8}, StreamWire entries bits out →
      ∀ (cursor : Cursor) (acc : List UInt8), cursor.bits = bits →
        Internal.readSymbols entries out.length cursor acc = .ok (acc.reverse ++ out)
  | _, _, .done, cursor, acc, bits => by
    have : cursor.isEmpty = true := (ReverseBits.isEmpty_iff cursor).mpr bits
    simp [Internal.readSymbols, this]
  | _, _, .symbol (entry := entry) member length value rest, cursor, acc, bits => by
    obtain ⟨next, hSymbol, nextBits⟩ :=
      readSymbol_complete canonical bits length value entries (fun _ m => m) member
    have tail := readSymbols_complete canonical rest next (entry.symbol.toUInt8 :: acc) nextBits
    simp only [List.length_cons, Internal.readSymbols, hSymbol, tail, List.reverse_cons,
      List.append_assoc, List.singleton_append]

/-- Over a table laid out by `TableWire`, a stream of the relation is read
with its exact output. -/
theorem readStream_complete {tree : Huffman.Weights.Tree} {table : Table}
    (layout : TableWire tree table) {input out : List UInt8} {cursor : Cursor}
    (start : ReverseBits.StartWire input cursor)
    (stream : StreamWire table.entries cursor.bits out) :
    Internal.readStream table out.length input = .ok out := by
  have opened := Proofs.Formats.Compression.Zstd.ReverseBits.Complete.start_complete start
  have read := readSymbols_complete (canonical_of_table layout) stream cursor [] rfl
  simp only [Internal.readStream, opened, read, List.reverse_nil, List.nil_append]

end Silmaril.Proofs.Formats.Compression.Zstd.Huffman.SingleStream.Complete
