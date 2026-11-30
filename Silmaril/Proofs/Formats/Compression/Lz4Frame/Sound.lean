module

public import Silmaril.Formats.Compression.Lz4Frame.Defs
import Silmaril.Formats.Compression.Lz4Raw.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4Frame

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lz4Frame

private theorem hasLength_sound {n : Nat} {bytes : List UInt8}
    (h : Lz4Raw.Internal.hasLength n bytes = true) : bytes.length = n := by
  induction n generalizing bytes with
  | zero => cases bytes <;> simp_all [Lz4Raw.Internal.hasLength]
  | succ n ih => cases bytes <;> simp_all [Lz4Raw.Internal.hasLength]

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem block_sound {bounds : Bounds} {frame : Frame} {out : List UInt8}
    (h : Internal.decodeBlock bounds frame = .ok out) :
    out.length = bounds.expectedSize ∧ frame.Output out := by
  cases blockEq : frame.block with
  | none =>
    simp only [Internal.decodeBlock, Frame.Output, blockEq] at h ⊢
    split at h <;> simp_all
  | some block =>
    simp only [Internal.decodeBlock, Frame.Output, blockEq] at h ⊢
    split at h
    · rename_i stored
      simp only [stored, ite_true]
      split at h <;> simp_all
    · rename_i stored
      simp only [stored]
      have rawOk : Lz4Raw.decode { bounds with compressedSize := block.payload.length }
          block.payload = .ok out := by
        revert h
        cases Lz4Raw.decode { bounds with compressedSize := block.payload.length } block.payload <;>
          simp_all [Except.mapError]
      obtain ⟨raw, wire, denotes, _, _, exact, _⟩ := Lz4Raw.decode_sound rawOk
      exact ⟨exact, raw, wire, denotes⟩

theorem decode_sound {bounds : Bounds} {input out : List UInt8}
    (success : decode bounds input = .ok out) : Wire bounds input out := by
  unfold decode at success
  split at success
  · contradiction
  rename_i compressed
  split at success
  · contradiction
  rename_i output
  split at success
  · contradiction
  rename_i extent
  obtain ⟨frame, _, success⟩ := bind_ok success
  split at success
  · contradiction
  rename_i size
  split at success
  · contradiction
  rename_i maximum
  obtain ⟨bytes, block, success⟩ := bind_ok success
  by_cases checksumOk : frame.val.trailer =
      (if bit frame.val.header.flags 2 then checksum bytes else [])
  · simp only [ite_eq_left checksumOk, Except.ok.injEq] at success
    subst out
    have inputLength : input.length = bounds.compressedSize :=
      hasLength_sound (by simpa using extent)
    obtain ⟨outputLength, denotation⟩ := block_sound block
    exact ⟨inputLength, inputLength ▸ Nat.le_of_not_gt compressed, outputLength,
      outputLength ▸ Nat.le_of_not_gt output, frame.val, frame.property, by simpa using size,
      outputLength ▸ Nat.le_of_not_gt maximum, denotation, checksumOk⟩
  · simp [checksumOk] at success

end Silmaril.Proofs.Formats.Compression.Lz4Frame
