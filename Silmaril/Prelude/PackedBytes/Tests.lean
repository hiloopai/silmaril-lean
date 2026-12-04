module

import Silmaril.Prelude.PackedBytes.Thms

/-! Checked packed-byte API examples.  Every example is kernel checked. -/

open Silmaril Silmaril.PackedBytes

def sample : PackedBytes 3 :=
  ⟨PackedNat.ofNatLt 0x0080EF (by decide)⟩

example : (zero : PackedBytes 0).toList = [] := by decide +kernel
example : (zero : PackedBytes 0).toByteArray.data.toList = [] := by decide +kernel

example : sample.toList = [0xEF, 0x80, 0x00] := by decide +kernel
example : sample.toByteArray.data.toList = [0xEF, 0x80, 0x00] := by decide +kernel
example : sample.get 0 = 0xEF := by decide +kernel
example : sample.get 1 = 0x80 := by decide +kernel
example : sample.get 2 = 0x00 := by decide +kernel

example : (sample.slice 1 2 (by decide)).toList = [0x80, 0x00] := by decide +kernel
example : sample.slice? 1 2 = some (sample.slice 1 2 (by decide)) := by decide +kernel
example : sample.slice? 2 2 = none := by decide +kernel

example : (ofNat? 0x10000 : Option (PackedBytes 2)) = none := by decide +kernel
example : (ofNat? 0xFFFF : Option (PackedBytes 2)).isSome := by decide +kernel

example : (ofListExact? [0x00, 0x80, 0x00] : Option (PackedBytes 3)).isSome := by
  decide +kernel
example : (ofListExact? [0x00, 0x80] : Option (PackedBytes 3)) = none := by
  decide +kernel
example : (ofList? [] : Option (PackedBytes 3)).isSome := by decide +kernel
example : (ofListExact? [] : Option (PackedBytes 0)) = some 0 := by decide +kernel

example : (sizedByteArrayEquiv 0) (zero : PackedBytes 0) =
    (zero : PackedBytes 0).toSizedByteArray := rfl
example : sizedByteArrayEquiv 3 (ofNat? 0x0080EF).get! =
    (ofNat? 0x0080EF).get!.toSizedByteArray := rfl
example : (Dynamic.ofByteArray (⟨⟨[0x00, 0x80, 0x00]⟩⟩ : ByteArray)).toByteArray =
    (⟨⟨[0x00, 0x80, 0x00]⟩⟩ : ByteArray) :=
  Dynamic.toByteArray_ofByteArray _
example : Dynamic.ofByteArray ((⟨3, sample⟩ : PackedBytes.Dynamic).toByteArray) =
    (⟨3, sample⟩ : PackedBytes.Dynamic) := Dynamic.ofByteArray_toByteArray _

def low : PackedBytes 2 := ⟨PackedNat.ofNatLt 0x00FF (by decide)⟩
def high : PackedBytes 2 := ⟨PackedNat.ofNatLt 0xFF00 (by decide)⟩

example : (low ^^^ high).toList = [0xFF, 0xFF] := by decide +kernel
example : (join low high).toList = [0xFF, 0x00, 0x00, 0xFF] := by decide +kernel

example : decodeRolling 4 0x0080EF = KBytes.unpack 4 0x0080EF :=
  rolling_eq_unpack 4 0x0080EF
example : decodeChunked 2 2 0x0080EF = KBytes.unpack 4 0x0080EF :=
  chunked_eq_unpack 2 2 0x0080EF
