module

import Silmaril.Elf.CAbi.Parsing.Thms

@[expose] public section

namespace Silmaril.Elf.CAbi.Parsing.Tests

open Silmaril Silmaril.Elf.CAbi.Parsing

private def u16 : Decoder Nat := Decoder.natLE 2

private def sample : List UInt8 := [0x34, 0x12, 0xAA]

example : Decoder.exactList u16 [0x34, 0x12] = .ok 0x1234 := by rfl

example : Decoder.exactList u16 [0x34] = .error (.tooShort 1 2) := by rfl

example : Decoder.exactList u16 sample = .error (.tooLong 3 2) := by rfl

example : Decoder.exactByteArray u16 ⟨#[0x34, 0x12]⟩ = .ok 0x1234 := by rfl

example : Decoder.exactPacked u16 ⟨2, ByteVec.ofNatWrap 2 0x1234⟩ = .ok 0x1234 := by rfl

example : Decoder.exactVec u16 (ByteVec.ofNatWrap 2 0x1234) = .ok 0x1234 := by rfl

example : Decoder.decodePrefixList u16 sample = .ok (0x1234, [0xAA]) := by rfl

example : Decoder.decodePrefixByteArray u16 ⟨#[0x34, 0x12, 0xAA]⟩ =
    .ok (0x1234, ⟨#[0xAA]⟩) := by rfl

example : Decoder.decodePrefixPacked u16 ⟨3, ByteVec.ofNatWrap 3 0xAA1234⟩ =
    .ok (0x1234, ⟨1, ByteVec.ofNatWrap 1 0xAA⟩) := by rfl

example : Decoder.decodePrefixVec u16 (ByteVec.ofNatWrap 3 0xAA1234) =
    .ok (0x1234, ByteVec.ofNatWrap 1 0xAA) := by rfl

private def toyMemory : Silmaril.Process.Memory :=
  { regions := [{ base := 0, size := 3, permissions := ⟨true, false, false⟩ }]
    bytes := Silmaril.Process.Memory.install ∅ 0 [0x34, 0x12, 0xAA] }

example : Decoder.readMemory u16 toyMemory 2 = .error .memoryUnavailable := by
  simp [Decoder.readMemory, toyMemory, u16, Silmaril.Process.Memory.readBytes,
    Decoder.natLE, Silmaril.Process.Memory.readWith, Silmaril.Process.Memory.checkSpan,
    Silmaril.Process.Memory.permits, Silmaril.Process.Region.Contains,
    Silmaril.Process.Permissions.allows, Silmaril.Process.addressLimit,
    Silmaril.Process.Memory.install, Silmaril.Process.Memory.readBacking]

example {memory : Silmaril.Process.Memory} {address : Nat} {value : Nat} {consumed : Nat}
    (h : Decoder.readMemory u16 memory address = .ok (value, consumed)) : consumed = 2 := by
  exact Decoder.readMemory_consumes u16 h

private def u16ThenU8 : Decoder (UInt16 × UInt8) :=
  Decoder.u16LE.pair Decoder.u8

example : Decoder.exactList u16ThenU8 sample = .ok (0x1234, 0xAA) := by rfl

example : Decoder.exactByteArray u16ThenU8 ⟨#[0x34, 0x12, 0xAA]⟩ = .ok (0x1234, 0xAA) := by rfl

example : Decoder.exactVec u16ThenU8 (ByteVec.ofNatWrap 3 0xAA1234) = .ok (0x1234, 0xAA) := by rfl

private def evenU16 : Decoder { n : Nat // n % 2 = 0 } :=
  u16.refine (fun n => n % 2 = 0)

example : Decoder.exactList evenU16 [0x34, 0x12] = .ok ⟨0x1234, by decide⟩ := by rfl

example : Decoder.exactList evenU16 [0x35, 0x12] = .error .invalid := by rfl

-- Length error takes precedence over profile rejection.
example : Decoder.exactByteArray evenU16 ⟨#[0x35]⟩ = .error (.tooShort 1 2) := by rfl

example : Decoder.exactByteArray evenU16 ⟨#[0x35, 0x12, 0xAA]⟩ = .error (.tooLong 3 2) := by rfl

example : Decoder.decodePrefixByteArray evenU16 ⟨#[0x35, 0x12, 0xAA]⟩ = .error .invalid := by rfl

example : u16ThenU8.IsTotal := Decoder.u16LE_isTotal.pair Decoder.u8_isTotal

end Silmaril.Elf.CAbi.Parsing.Tests
