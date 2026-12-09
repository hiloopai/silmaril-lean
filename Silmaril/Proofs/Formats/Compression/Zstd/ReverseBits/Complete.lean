module

public import Silmaril.Formats.Compression.Zstd.ReverseBits.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Contracts
import Init.Omega

public section

/-! Completeness of the reverse-bitstream start and field reads. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Complete

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.ReverseBits

/-- The end marker of the relation is found by the reader. -/
theorem start_complete {input : List UInt8} {cursor : Cursor} (wire : StartWire input cursor) :
    start input = some cursor := by
  obtain ⟨front, last, width, rfl, _, lo, hi, rfl⟩ := wire
  have positive : last.toNat ≠ 0 := by have := Nat.one_le_two_pow (n := width); omega
  have log : last.toNat.log2 = width := (Nat.log2_eq_iff positive).mpr ⟨lo, hi⟩
  simp [start, positive, log]

theorem next_some {cursor : Cursor} (available : 0 < cursor.remaining) :
    ∃ bit tail, Internal.next cursor = some (bit, tail) ∧
      tail.remaining + 1 = cursor.remaining := by
  obtain ⟨current, count, prior⟩ := cursor
  cases count with
  | zero =>
    cases prior with
    | nil => simp [Cursor.remaining] at available
    | cons byte tail =>
      exact ⟨_, _, rfl, by simp [Cursor.remaining]; omega⟩
  | succ n => exact ⟨_, _, rfl, by simp [Cursor.remaining]; omega⟩

theorem readLoop_some :
    ∀ (width : Nat) {cursor : Cursor} (acc : Nat), width ≤ cursor.remaining →
      ∃ value rest, Internal.readLoop width cursor acc = some (value, rest)
  | 0, cursor, acc, _ => ⟨acc, cursor, rfl⟩
  | width + 1, cursor, acc, enough => by
    obtain ⟨bit, tail, hNext, hRem⟩ := next_some (cursor := cursor) (by omega)
    obtain ⟨value, rest, hLoop⟩ :=
      readLoop_some width (cursor := tail) (acc * 2 + bit.toNat) (by omega)
    refine ⟨value, rest, ?_⟩
    simp only [Internal.readLoop, hNext, bind, Option.bind]
    exact hLoop

/-- A field that is a prefix of the unread bits is read, leaving exactly the
rest. -/
theorem read_complete {cursor : Cursor} {field tail : List Bit}
    (bits : cursor.bits = field ++ tail) :
    ∃ rest, read field.length cursor = some (Bit.bitsToNatMSB field, rest) ∧ rest.bits = tail := by
  have enough : field.length ≤ cursor.remaining := by
    rw [← Proofs.Formats.Compression.Zstd.ReverseBits.bits_length, bits]; simp
  obtain ⟨value, rest, hRead⟩ := readLoop_some field.length 0 enough
  obtain ⟨field', split, length, rfl, _, _⟩ :=
    Proofs.Formats.Compression.Zstd.ReverseBits.read_sound hRead
  rw [bits] at split
  obtain ⟨rfl, rfl⟩ := List.append_inj split length.symm
  exact ⟨rest, hRead, rfl⟩

end Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Complete
