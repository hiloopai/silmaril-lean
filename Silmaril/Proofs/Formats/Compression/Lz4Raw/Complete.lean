module

public import Silmaril.Formats.Compression.Lz4Raw.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Raw.Sound
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4Raw.Complete

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lz4Raw
open Silmaril.Formats.Compression.Lz4Raw.Internal

theorem hasLength_self : ∀ bytes : List UInt8, hasLength bytes.length bytes = true
  | [] => rfl
  | _ :: bytes => by simp [hasLength, hasLength_self bytes]

theorem readExtension_complete {bytes : List UInt8} {extra : Nat} (ext : Extension bytes extra) :
    ∀ (room total : Nat) (rest : List UInt8), extra ≤ room →
      readExtension room total (bytes ++ rest) = .ok (total + extra, rest) := by
  induction ext with
  | stop last short =>
    intro room total rest fits
    simp only [List.cons_append, List.nil_append, readExtension]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | next tail ih =>
    rename_i bytes extra
    intro room total rest fits
    simp only [List.cons_append, readExtension]
    have h255 : (255 : UInt8).toNat = 255 := rfl
    rw [h255, ite_eq_right (by omega), ite_eq_left rfl,
      ih (room - 255) (total + 255) rest (by omega)]
    congr 2
    omega

theorem readLength_complete {nibble value : Nat} {bytes : List UInt8}
    (field : LengthField nibble bytes value) (room : Nat) (rest : List UInt8)
    (fits : value ≤ room) : readLength nibble room (bytes ++ rest) = .ok (value, rest) := by
  cases field with
  | short value small =>
    simp only [List.nil_append, readLength]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | long ext =>
    rename_i extra
    simp only [readLength]
    rw [ite_eq_right (by omega)]
    simp only [ite_true]
    exact readExtension_complete ext (room - 15) 15 rest (by omega)

theorem takeLiterals_complete (literals rest : List UInt8) :
    takeLiterals literals.length (literals ++ rest) = .ok (literals, rest) := by
  simp [takeLiterals, List.splitAt_eq]

theorem takeLiterals_all (literals : List UInt8) :
    takeLiterals literals.length literals = .ok (literals, []) := by
  simpa using takeLiterals_complete literals []

theorem prependReversed_cons (sequence : MatchSequence) (rev : List MatchSequence)
    (block : Block) :
    prependReversed (sequence :: rev) block = prependReversed rev (.more sequence block) := by
  simp [prependReversed]

theorem readBlock_complete {bytes : List UInt8} {block : Block} (wire : Wire bytes block) :
    ∀ (fuel : Nat) (rev : List MatchSequence), bytes.length ≤ fuel →
      readBlockWith true fuel block.outputSize bytes rev = .ok (prependReversed rev block) := by
  induction wire with
  | final field nonzero =>
    rename_i token litExt literals
    intro fuel rev fits
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      simp only [readBlockWith, Block.outputSize, bind, Except.bind]
      rw [readLength_complete field _ _ (Nat.le_refl _)]
      simp only
      rw [takeLiterals_all]
      simp only
      rw [ite_eq_right (by simp), ite_eq_right (by omega)]
  | more literalField matchField rest ih =>
    rename_i token lo hi litExt literals matchExt bytes matchCode restBlock
    intro fuel rev fits
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      have restFits : bytes.length ≤ fuel := by simp at fits; omega
      have hsize : (Block.more ⟨literals, lo.toNat + 256 * hi.toNat, 4 + matchCode⟩
          restBlock).outputSize = literals.length + (4 + matchCode) + restBlock.outputSize := rfl
      rw [hsize]
      generalize hroom : literals.length + (4 + matchCode) + restBlock.outputSize = room
      have input : litExt ++ literals ++ lo :: hi :: (matchExt ++ bytes) =
          litExt ++ (literals ++ lo :: hi :: (matchExt ++ bytes)) := by simp
      rw [input]
      simp only [readBlockWith, bind, Except.bind]
      rw [readLength_complete literalField _ _ (by omega)]
      simp only
      rw [takeLiterals_complete]
      simp only
      rw [ite_eq_right (by omega), readLength_complete matchField _ _ (by omega)]
      simp only
      have remaining : room - literals.length - (4 + matchCode) = restBlock.outputSize := by
        omega
      rw [remaining, ih fuel _ restFits, prependReversed_cons]

theorem expand_complete {lastMatch : Option Nat} {history result : List UInt8} {block : Block}
    (denotes : Denotes lastMatch history block result) :
    ∀ out : Array UInt8, out.toList = history →
      ∃ out', expand lastMatch out block = .ok out' ∧ out'.toList = result := by
  induction denotes with
  | final tail =>
    rename_i lastMatch history literals
    intro out same
    refine ⟨out.appendList literals, ?_, by simp [same]⟩
    simp [expand, tail]
  | more positive within rest ih =>
    rename_i lastMatch history result restBlock sequence
    intro out same
    have size :
        (out.appendList sequence.literals).size = history.length + sequence.literals.length := by
      rw [← Array.length_toList]; simp [same]
    obtain ⟨out', hExpand, hList⟩ := ih (Deflate.copyBackArr sequence.offset
      (out.appendList sequence.literals) sequence.length) (by
        rw [Deflate.copyBackArr_toList]; simp [same])
    refine ⟨out', ?_, hList⟩
    simp only [expand]
    rw [ite_eq_left ⟨positive, by omega⟩]
    exact hExpand

theorem decode_complete {bounds : Bounds} {input out : List UInt8} {block : Block}
    (wire : Wire input block) (denotes : Denotes none [] block out)
    (compressed : input.length = bounds.compressedSize)
    (compressedFits : bounds.compressedSize ≤ bounds.compressedLimit)
    (expanded : out.length = bounds.expectedSize)
    (expandedFits : bounds.expectedSize ≤ bounds.outputLimit) :
    decode bounds input = .ok out := by
  have size : block.outputSize = bounds.expectedSize := by
    have := Proofs.Formats.Compression.Lz4Raw.denotes_length denotes
    simp at this; omega
  obtain ⟨out', hExpand, hList⟩ := expand_complete denotes #[] rfl
  simp only [decode, decodeWith, parseWith, bind, Except.bind]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ← compressed, hasLength_self,
    ite_eq_left rfl, compressed, ← size, readBlock_complete wire _ [] (by omega)]
  simp only [prependReversed, List.foldl_nil, hExpand, pure, Except.pure, hList]

end Silmaril.Proofs.Formats.Compression.Lz4Raw.Complete
