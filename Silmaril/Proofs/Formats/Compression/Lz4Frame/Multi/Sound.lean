module

public import Silmaril.Formats.Compression.Lz4Frame.Multi.Defs
import Silmaril.Formats.Compression.Lz4Raw.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lz4Frame (Block bit checksum)
open Silmaril.Formats.Compression.Lz4Frame.Multi
open Silmaril.Formats.Compression.Lz4Frame.Multi.Internal

private theorem bind_ok {ε α β : Type} {input : Except ε α} {next : α → Except ε β} {out : β}
    (success : (input >>= next) = .ok out) : ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, success⟩

private theorem mapError_ok {α ε δ : Type} {input : Except ε α} {wrap : ε → δ} {out : α}
    (success : input.mapError wrap = .ok out) : input = .ok out := by
  cases input <;> cases success
  rfl

private theorem decodeBlock_sound {cap : Nat} {block : Block} {piece : List UInt8}
    (success : decodeBlock cap block = .ok piece) : block.Output piece ∧ piece.length ≤ cap := by
  unfold decodeBlock at success
  unfold Block.Output
  split at success
  · rename_i stored
    simp only [stored, ite_true]
    split at success
    · rename_i fits
      cases Except.ok.inj success
      exact ⟨rfl, fits⟩
    · contradiction
  · rename_i stored
    simp only [stored]
    obtain ⟨raw, shape, meaning, _, fits⟩ := Lz4Raw.decodeBounded_sound (mapError_ok success)
    exact ⟨⟨raw, shape, meaning⟩, fits⟩

private theorem decodeBlocks_sound {maximum room : Nat} {blocks : List Block}
    {pieces : List (List UInt8)} (success : decodeBlocks maximum room blocks = .ok pieces) :
    List.Forall₂ (fun block piece => block.Output piece ∧ piece.length ≤ maximum) blocks pieces ∧
    pieces.flatten.length = room := by
  induction blocks generalizing room pieces with
  | nil =>
    simp only [decodeBlocks] at success
    split at success
    · rename_i empty
      cases Except.ok.inj success
      exact ⟨.nil, empty.symm⟩
    · contradiction
  | cons block blocks ih =>
    simp only [decodeBlocks] at success
    obtain ⟨piece, first, success⟩ := bind_ok success
    obtain ⟨tail, later, success⟩ := bind_ok success
    obtain ⟨meaning, fits⟩ := decodeBlock_sound first
    obtain ⟨rest, length⟩ := ih later
    cases Except.ok.inj success
    refine ⟨.cons ⟨meaning, Nat.le_trans fits (Nat.min_le_left ..)⟩ rest, ?_⟩
    have roomFits := Nat.le_trans fits (Nat.min_le_right maximum room)
    rw [List.flatten_cons, List.length_append, length]
    omega

theorem decodeCounted_sound {bounds : Bounds} {input out : List UInt8} {blocks : Nat}
    (success : decodeCounted bounds input = .ok (blocks, out)) : CountedWire bounds input blocks out := by
  unfold decodeCounted at success
  split at success
  · contradiction
  rename_i inputFits
  split at success
  · contradiction
  rename_i outputFits
  split at success
  · contradiction
  rename_i workFits
  split at success
  · contradiction
  rename_i inputExact
  obtain ⟨parsed, _, success⟩ := bind_ok success
  dsimp only at success
  split at success
  · contradiction
  rename_i size
  obtain ⟨pieces, decoded, success⟩ := bind_ok success
  by_cases trailer : parsed.val.trailer =
      (if bit parsed.val.header.flags 2 then checksum pieces.flatten else [])
  · simp only [ite_eq_left trailer, Except.ok.injEq] at success
    cases success
    obtain ⟨encoded, count⟩ := parsed.property
    obtain ⟨denotes, length⟩ := decodeBlocks_sound decoded
    have actual : input.length = bounds.compressedSize := Lz4Raw.hasLength_sound (by simpa using inputExact)
    have work := Nat.le_trans count (Nat.min_le_right bounds.blockLimit (bounds.workLimit - bounds.byteWork))
    exact ⟨actual, actual ▸ Nat.le_of_not_gt inputFits, length, length ▸ Nat.le_of_not_gt outputFits,
      Nat.le_trans count (Nat.min_le_left ..), by omega, parsed.val, pieces, encoded, by simpa using size,
      rfl, denotes, rfl, trailer⟩
  · simp [trailer] at success

theorem decode_sound {bounds : Bounds} {input out : List UInt8}
    (success : decode bounds input = .ok out) : Wire bounds input out := by
  cases result : decodeCounted bounds input with
  | error cause => simp [decode, result, Except.map] at success
  | ok pair =>
    obtain ⟨count, bytes⟩ := pair
    have same : bytes = out := by simpa [decode, result, Except.map] using success
    subst out
    have checked := decodeCounted_sound result
    obtain ⟨frame, pieces, encoded, size, measured, piecesOk, joined, trailer⟩ := checked.encoded
    exact ⟨checked.inputLength, checked.inputBound, checked.outputLength, checked.outputBound,
      frame, pieces, encoded, size, measured.symm ▸ checked.blocks, measured.symm ▸ checked.work,
      piecesOk, joined, trailer⟩

end Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi
