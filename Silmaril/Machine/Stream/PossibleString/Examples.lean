module

public import Silmaril.Machine.Stream.PossibleString.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
import Silmaril.Prelude.Stream.Thms

/-! # Concrete byte-observation examples

Checked by the kernel: present zero bytes read `some 0`, logical EOF reads `none`,
and packed little-endian words are observed low lane first.
-/

@[expose] public section

namespace Silmaril.PossibleString.ByteObservation

open Silmaril.Cellwise
open Silmaril.Streams
open Silmaril.Machine.HDD (File)

private def sample : List UInt8 := [0xA3, 0x9C, 0x20, 0xE7]

private def sampleBytes : KBytes := .leaf sample.length (KBytes.leVal sample)

example : sampleBytes.toByteArray = ⟨⟨sample⟩⟩ := by
  decide +kernel

example : ofKBytes sampleBytes 0 = some 0xA3 ∧
    ofKBytes sampleBytes 3 = some 0xE7 ∧
    ofKBytes sampleBytes 4 = none := by
  decide +kernel

example : support (ofList sample).toPoint = {0, 1, 2, 3} := by
  ext i
  simp [support_toPoint, sample, Option.isSome_iff_ne_none]
  omega

/-- A generic observation can have an interior hole: offset `1` is absent while offset
`2` is present. No dense adapter, here a list, observes it. -/
private def holed : ByteObservation := fun i =>
  if i = 1 then none else if i = 2 then some 0 else none

example : ∀ xs : List UInt8, ofList xs ≠ holed := by
  intro xs e
  have h1 : ofList xs 1 = none := congrFun e 1
  have h2 : ofList xs 2 = some 0 := congrFun e 2
  rw [ofList_eq_none_iff] at h1
  simp [List.getElem?_eq_none (by omega : xs.length ≤ 2)] at h2

/-! ## Endianness -/

/-- The packed little-endian word of `A3 9C 20 E7` is `0xE7209CA3`. -/
example : (PackedNat.ofNatWrap 0xE7209CA3 : PackedNat 32).toListLE = sample := by
  decide +kernel

/-- The whole-word spelling `0xA39C20E7` stores the bytes in the opposite order. -/
example : (PackedNat.ofNatWrap 0xA39C20E7 : PackedNat 32).toListLE =
    [0xE7, 0x20, 0x9C, 0xA3] := by
  decide +kernel

example : ofFixedBits (FixedBits.ofPackedLE (PackedNat.ofNatWrap 0xE7209CA3 : PackedNat (8 * 4))) =
    ofList sample := by
  rw [ofFixedBits_ofPackedLE]
  exact congrArg ofList (by decide +kernel)

/-! ## Present zero versus EOF -/

/-- A stored zero in a `KBytes` leaf is present; the cached length ends the bytes. -/
example : ofKBytes (.leaf 2 0xA3) 1 = some 0 ∧ ofKBytes (.leaf 2 0xA3) 2 = none := by
  decide +kernel

/-- A zero-tailed stream returns `0` both for a stored zero and past EOF; the
observation separates them. -/
example : let s := ByteAligned.ofBytes [0xA3, 0x00]
    s.val.bits.toBytes.get 1 = 0 ∧ s.val.bits.toBytes.get 2 = 0 ∧
    ofByteAligned s 1 = some 0 ∧ ofByteAligned s 2 = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ByteAligned.ofBytes, ByteStream.toBytes_toBits]; decide
  · simp only [ByteAligned.ofBytes, ByteStream.toBytes_toBits]; decide
  · rw [ofByteAligned_ofBytes]; decide
  · rw [ofByteAligned_ofBytes]; decide

/-- Two pages of two bytes: `A3 00` stored, then a sparse zero page. The logical
length `3` ends inside the zero page. -/
private def sparseFile : File 1 where
  height := 1
  byteLength := 3
  root := .branch (.leaf (PackedNat.ofNatWrap 0x00A3)) .zero
  fits := by decide

example : ofFile sparseFile 0 = some 0xA3 ∧ ofFile sparseFile 1 = some 0 ∧
    ofFile sparseFile 2 = some 0 ∧ ofFile sparseFile 3 = none ∧
    sparseFile.readByte 3 = 0 := by
  decide +kernel

/-- One sector `00 FF` with logical length `1`: the physical `FF` past EOF is not
observed, and `readByte` reports `0` there. -/
private def truncatedFile : File 1 where
  height := 0
  byteLength := 1
  root := .leaf (PackedNat.ofNatWrap 0xFF00)
  fits := by decide

example : ofFile truncatedFile 0 = some 0 ∧ ofFile truncatedFile 1 = none ∧
    truncatedFile.readByte 1 = 0 := by
  decide +kernel

/-! ## Value-only device observation -/

/-- One four-byte sector `A3 00 00 77` with logical length `3`. -/
private def denseFile : File 2 where
  height := 0
  byteLength := 3
  root := .leaf (PackedNat.ofNatWrap 0x770000A3)
  fits := by decide

/-- Different page sizes, heights and sparse shapes, same logical bytes. -/
example : ofFile sparseFile = ofFile denseFile :=
  ofFile_inj.2 (by decide +kernel)

end Silmaril.PossibleString.ByteObservation
