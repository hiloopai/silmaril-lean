module

import Silmaril.Prelude.Stream.Finite.Padding.Thms
import Silmaril.Prelude.Stream.Finite.Views.Thms

/-! # Finite stream regression examples -/

namespace Silmaril.Streams

private def raw : FiniteRaw := ⟨⟨fun i => i == 0 || i == 8⟩, 2⟩
private def canonical : FiniteValid := FiniteValid.ofList [true, false]

example : (FiniteValid.ofList []).toList = [] := rfl
example : (FiniteValid.ofList []).toFiniteRaw.get? 0 = none := rfl
example : (ByteAligned.ofBytes []).toBytes = [] := rfl
example : (PaddedBytes.ofFinite (FiniteValid.ofList [])).bytes = [] := rfl

example : raw.get? 1 = some false := rfl
example : raw.get? 2 = none := rfl
example : raw.bits.get 8 = true := rfl
example : raw.normalize.bits.get 8 = false := rfl
example : raw.normalize.toList = [true, false] := rfl

example : (FiniteValid.ofList [true]).bits = canonical.bits := by
  apply BitStream.ext
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

example : (FiniteValid.ofList [true]).bitLength ≠ canonical.bitLength := by decide

example : Quotient.mk (FiniteView.prefixSetoid StreamRepresentation.byteRanges)
      (FiniteView.ofRaw _ raw) =
    Quotient.mk _ (FiniteView.ofRaw _ canonical.toFiniteRaw) := by
  apply Quotient.sound
  apply (FiniteView.prefixSetoid_iff _ _).mpr
  rw [FiniteView.toRaw_ofRaw, FiniteView.toRaw_ofRaw]
  exact (FiniteRaw.toList_eq_iff raw canonical.toFiniteRaw).mp rfl

example (s : FiniteRaw) (start : Nat) :
    (FiniteView.ofRaw StreamRepresentation.bitRanges s).stream.get start 0 = 0 := rfl
example (s : FiniteRaw) (width start : Nat) :
    (FiniteView.ofRaw StreamRepresentation.alignedRanges s).stream.get width start 0 = 0 := rfl
example (s : FiniteRaw) (start : Nat) :
    (FiniteView.ofRaw StreamRepresentation.byteRanges s).stream.get start 0 = 0 := rfl
example (s : FiniteRaw) (i : Nat) :
    (FiniteView.ofRaw StreamRepresentation.natBlocks s).stream.get 0 i = 0 := rfl
example (s : ZeroWidthView) :
    ZeroWidthView.prefixQuotientEquiv (Quotient.mk _ s) = () := rfl

example : (ByteAligned.ofBytes [0x81, 0]).toBytes = [0x81, 0] := by decide
example : (ByteAligned.ofBytes [0x81, 0]).val.bitLength = 16 := rfl
example : (ByteAligned.ofBytes [0x81, 0]).val.toFiniteRaw.get? 15 = some false := rfl
example : (ByteAligned.ofBytes [0x81, 0]).val.toFiniteRaw.get? 16 = none := rfl
example : ByteAlignedView.prefixQuotientEquiv
    (Quotient.mk _ (ByteAlignedView.ofBytes [0x81, 0])) = [0x81, 0] :=
  ByteAlignedView.toBytes_ofBytes _

private def twoBytes : FiniteRaw := (ByteAligned.ofBytes [0x81, 0x40]).val.toFiniteRaw

example : (FiniteView.ofRaw StreamRepresentation.bitRanges twoBytes).stream.get 0 16 =
    0x8140 := by decide
example : (FiniteView.ofRaw StreamRepresentation.byteRanges twoBytes).stream.get 0 2 =
    0x4081 := by decide

example : (PaddedBytes.ofFinite (FiniteValid.ofList [true, false, true])).bytes = [0xa0] := by decide

private def eightBits : FiniteValid :=
  FiniteValid.ofList [true, false, false, false, false, false, false, true]

private def nineBits : FiniteValid :=
  FiniteValid.ofList [true, false, false, false, false, false, false, true, true]

example : (PaddedBytes.ofFinite eightBits).bytes = [0x81] := by decide
example : (PaddedBytes.ofFinite nineBits).bytes = [0x81, 0x80] := by decide
example : (PaddedBytes.ofFinite nineBits).bitLength = 9 := rfl
example : (PaddedBytes.ofFinite nineBits).toFinite.toFiniteRaw.get? 8 = some true := rfl
example : (PaddedBytes.ofFinite nineBits).toFinite.toFiniteRaw.get? 9 = none := rfl

end Silmaril.Streams
