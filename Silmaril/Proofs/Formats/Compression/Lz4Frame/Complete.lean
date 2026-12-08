module

public import Silmaril.Formats.Compression.Lz4Frame.Defs
import Silmaril.Formats.Compression.Lz4Raw.Thms
import Silmaril.Proofs.Formats.Compression.Lz4Raw.Complete
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4Frame.Complete

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lz4Frame
open Silmaril.Formats.Compression.Lz4Frame.Internal

theorem cut_append (front back : List UInt8) :
    (cut front.length (front ++ back)).map Subtype.val = .ok (front, back) := by
  simp [cut, Except.map]

theorem cut_of_length {front back : List UInt8} {count : Nat} (length : front.length = count) :
    cut count (front ++ back) = .ok ⟨(front, back), length, rfl⟩ := by
  subst length
  simp [cut]

theorem readHeader_complete {header : Header} (valid : header.Valid) (rest : List UInt8) :
    (readHeader (header.bytes ++ rest)).map Subtype.val = .ok (header, rest) := by
  obtain ⟨flagsOk, maxOk, sizeLength, checkOk⟩ := valid
  obtain ⟨flags, bd, sizeBytes, check⟩ := header
  simp only at flagsOk maxOk sizeLength checkOk
  simp only [readHeader, Header.bytes, Header.descriptor, magic, List.cons_append,
    List.nil_append, readHeaderWith]
  simp only [flagsOk, dite_true]
  simp only [Header.maximum] at maxOk
  rw [dite_eq_left maxOk]
  simp only [Header.descriptor] at checkOk
  simp [cut, bind, Except.bind, Except.map, pure, Except.pure, ← sizeLength, ← checkOk]

theorem readBody_complete {header : Header} (block : Option Block)
    (valid : ∀ selected, block = some selected → selected.Valid header) (trailer : List UInt8) :
    (readBody header ((block.map Block.bytes).getD [] ++ endMark ++ trailer)).map Subtype.val =
      .ok (block, trailer) := by
  cases block with
  | none =>
    simp [readBody, cut, endMark, bind, Except.bind, Except.map, pure, Except.pure]
  | some selected =>
    obtain ⟨sizeWord, payload, check⟩ := selected
    obtain ⟨width, nonterminal, payloadLength, payloadFits, checkOk⟩ := valid _ rfl
    simp only at width nonterminal payloadLength payloadFits checkOk
    have endLength : endMark.length = 4 := rfl
    have shape : (Option.map Block.bytes (some ⟨sizeWord, payload, check⟩)).getD [] ++
        endMark ++ trailer = sizeWord ++ (payload ++ (check ++ (endMark ++ trailer))) := by
      simp [Block.bytes]
    rw [shape]
    unfold readBody
    rw [cut_of_length width]
    simp only [bind, Except.bind, nonterminal, dite_false]
    unfold readBlock
    rw [dite_eq_left (by rw [← payloadLength]; exact payloadFits)]
    simp only [bind, Except.bind]
    rw [cut_of_length payloadLength]
    simp only
    have checkLength : check.length =
        (if bit header.flags 4 = true then checksum payload else []).length := by rw [checkOk]
    rw [cut_of_length checkLength]
    simp only
    rw [dite_eq_left checkOk]
    simp only [pure, Except.pure]
    rw [cut_of_length endLength]
    simp [Except.map]

theorem ok_of_map_val {α : Type} {p : α → Prop} {e : Except Error {x // p x}} {v : α}
    (h : e.map Subtype.val = .ok v) : ∃ proof, e = .ok ⟨v, proof⟩ := by
  cases e with
  | error _ => simp [Except.map] at h
  | ok x =>
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    exact ⟨x.property, rfl⟩

theorem parse_complete {input : List UInt8} {frame : Frame} (encoded : frame.Encoded input) :
    (parse input).map Subtype.val = .ok frame := by
  obtain ⟨bytes, headerValid, blockValid, trailerLength⟩ := encoded
  obtain ⟨header, block, trailer⟩ := frame
  simp only at headerValid blockValid trailerLength
  subst bytes
  have shape : (⟨header, block, trailer⟩ : Frame).bytes =
      header.bytes ++ ((block.map Block.bytes).getD [] ++ endMark ++ trailer) := by
    simp [Frame.bytes]
  rw [shape]
  obtain ⟨headerProof, hHeader⟩ := ok_of_map_val (readHeader_complete headerValid
    ((block.map Block.bytes).getD [] ++ endMark ++ trailer))
  obtain ⟨bodyProof, hBody⟩ := ok_of_map_val (readBody_complete block blockValid trailer)
  unfold parse
  rw [hHeader]
  simp only [bind, Except.bind]
  rw [hBody]
  simp only
  rw [dite_eq_left trailerLength]
  simp [pure, Except.pure, Except.map]

theorem decodeBlock_complete {bounds : Bounds} {frame : Frame} {out : List UInt8}
    (output : frame.Output out) (expanded : out.length = bounds.expectedSize)
    (expandedFits : bounds.expectedSize ≤ bounds.outputLimit)
    (payloadFits : ∀ block, frame.block = some block →
      block.payload.length ≤ bounds.compressedLimit) :
    decodeBlock bounds frame = .ok out := by
  unfold Frame.Output at output
  unfold decodeBlock
  split
  · rename_i none
    rw [none] at output
    subst output
    simp at expanded
    simp [← expanded]
  · rename_i block some
    rw [some] at output
    unfold Block.Output at output
    split
    · rename_i stored
      simp only [stored, ite_true] at output
      subst output
      simp [expanded]
    · rename_i compressed
      simp only [compressed] at output
      obtain ⟨raw, wire, denotes⟩ := output
      rw [Lz4Raw.decode_complete (bounds := { bounds with compressedSize := block.payload.length })
        wire denotes rfl (payloadFits block some) expanded expandedFits]
      rfl

theorem decode_complete {bounds : Bounds} {input out : List UInt8}
    (wire : Wire bounds input out) : decode bounds input = .ok out := by
  obtain ⟨frameLength, frameBound, outputLength, outputBound,
    frame, encoded, sizeAgrees, maximum, output, trailer⟩ := wire
  obtain ⟨proof, hParse⟩ := ok_of_map_val (parse_complete encoded)
  have payloadFits : ∀ block, frame.block = some block →
      block.payload.length ≤ bounds.compressedLimit := by
    intro block member
    have length := congrArg List.length encoded.1
    simp [Frame.bytes, member, Block.bytes] at length
    omega
  unfold decode
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ← frameLength,
    Proofs.Formats.Compression.Lz4Raw.Complete.hasLength_self]
  have fitsBlock : ¬ frame.header.maximum < bounds.expectedSize := by omega
  simp only [ite_false, bind, Except.bind, hParse, sizeAgrees,
    not_true_eq_false, fitsBlock,
    decodeBlock_complete output outputLength (by omega : bounds.expectedSize ≤ bounds.outputLimit)
      payloadFits]
  simp [trailer]

end Silmaril.Proofs.Formats.Compression.Lz4Frame.Complete
