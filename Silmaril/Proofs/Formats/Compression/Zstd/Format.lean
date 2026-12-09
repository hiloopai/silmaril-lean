module

public import Silmaril.Formats.Compression.Zstd.Format.Defs
import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Zstd.Format

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.Format

theorem parseHeader_wire {frameData rest : List UInt8} {header : Header}
    (parsed : parseHeader frameData = some (header, rest)) :
    ∃ headerBytes, frameData = headerBytes ++ rest ∧ HeaderWire headerBytes header := by
  cases frameData with
  | nil => simp [parseHeader] at parsed
  | cons descriptor tail =>
    unfold parseHeader at parsed
    simp only at parsed
    split at parsed
    · simp at parsed
    · rename_i reserved
      split at parsed
      · simp at parsed
      · rename_i window r1 found
        split at parsed
        · simp at parsed
        · rename_i long
          simp only [Option.some.injEq, Prod.mk.injEq] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          have takeLength : ∀ (n : Nat) (bytes : List UInt8), n ≤ bytes.length → (bytes.take n).length = n :=
            fun n bytes h => by simp [List.length_take, Nat.min_eq_left h]
          have didLength := takeLength (didFieldSize (descriptor.toNat % 4)) r1 (by omega)
          have fcsLength := takeLength (fcsFieldSize (descriptor.toNat / 64) (decide (descriptor.toNat / 32 % 2 = 1)))
            (r1.drop (didFieldSize (descriptor.toNat % 4))) (by simp; omega)
          have assemble : r1 = r1.take (didFieldSize (descriptor.toNat % 4)) ++
              ((r1.drop (didFieldSize (descriptor.toNat % 4))).take
                  (fcsFieldSize (descriptor.toNat / 64) (decide (descriptor.toNat / 32 % 2 = 1))) ++
                (r1.drop (didFieldSize (descriptor.toNat % 4))).drop
                  (fcsFieldSize (descriptor.toNat / 64) (decide (descriptor.toNat / 32 % 2 = 1)))) := by
            rw [List.take_append_drop, List.take_append_drop]
          by_cases single : descriptor.toNat / 32 % 2 = 1
          · simp only [single, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at found
            obtain ⟨rfl, same⟩ := found
            rw [same]
            refine ⟨descriptor :: ([] ++ r1.take (didFieldSize (descriptor.toNat % 4)) ++
              (r1.drop (didFieldSize (descriptor.toNat % 4))).take
                (fcsFieldSize (descriptor.toNat / 64) (decide (descriptor.toNat / 32 % 2 = 1)))), ?_,
              descriptor, [], _, _, rfl, by omega, by simp [single], didLength, fcsLength, ?_⟩
            · conv => lhs; rw [assemble]
              simp
            · simp [single]
          · cases tail with
            | nil => simp [single] at found
            | cons w r =>
              simp only [single, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at found
              obtain ⟨rfl, same⟩ := found
              rw [same]
              refine ⟨descriptor :: ([w] ++ r1.take (didFieldSize (descriptor.toNat % 4)) ++
                (r1.drop (didFieldSize (descriptor.toNat % 4))).take
                  (fcsFieldSize (descriptor.toNat / 64) (decide (descriptor.toNat / 32 % 2 = 1)))), ?_,
                descriptor, [w], _, _, rfl, by omega, by simp [single], didLength, fcsLength, ?_⟩
              · conv => lhs; rw [assemble]
                simp
              · simp [single]

theorem frameWire_admitted {limits : CheckedFrame.Huffman.Limits} (tree : limits.tree = rfcTree)
    {input output : List UInt8} {header : Header}
    (wire : CheckedFrame.Huffman.FrameWire limits input output header) :
    Admitted ⟨limits.frame.output, limits.commandsPerBlock⟩ input output header := by
  obtain ⟨frame, commands, profile⟩ := limits
  simp only at tree
  subst tree
  obtain ⟨frameData, blocks, chunks, trailer, final, split, parsed, did, blocksWire, valid, flat,
    size, trailerEq⟩ := wire
  obtain ⟨headerBytes, frameSplit, headerWire⟩ := parseHeader_wire parsed
  exact ⟨headerBytes, blocks, chunks, trailer, final, by simp [split, frameSplit], headerWire, did,
    blocksWire, valid, flat, size, trailerEq⟩

theorem decode_decodes {limits : CheckedFrame.Huffman.Limits} (tree : limits.tree = rfcTree)
    {input output : List UInt8} (decoded : CheckedFrame.Huffman.decode limits input = .ok output) :
    ∃ header, Admitted ⟨limits.frame.output, limits.commandsPerBlock⟩ input output header ∧
      input.length ≤ limits.frame.input ∧ output.length ≤ limits.frame.output ∧
      header.windowSize ≤ limits.frame.window := by
  obtain ⟨header, wire, inputFits, outputFits, windowFits⟩ := CheckedFrame.Huffman.decode_sound decoded
  exact ⟨header, frameWire_admitted tree wire, inputFits, outputFits, windowFits⟩

end Silmaril.Proofs.Formats.Compression.Zstd.Format
