module

import Silmaril.Elf.CAbi.Adapters

/-! # Executable and kernel-reduced tests for ELF64 file header adapters -/

@[expose] public section

namespace Silmaril.Elf.CAbi.Adapters.Header.Tests

open Silmaril Silmaril.Elf.CAbi.Parsing Silmaril.Elf.CAbi.Header Silmaril.Elf.CAbi.Adapters

-- `ByteVec 64` is `BitVec 512`; allow kernel reduction of `2 ^ 512`/`2 ^ 528` and 64-byte loops in tests.
set_option exponentiation.threshold 1024
set_option maxRecDepth 2000

private def leBytes (width value : Nat) : List UInt8 :=
  KBytes.unpack width value

private def encodeRawEhdrList (h : RawEhdr) : List UInt8 :=
  h.e_ident.toList.map UInt8.ofBitVec ++
  leBytes 2 h.e_type.toNat ++
  leBytes 2 h.e_machine.toNat ++
  leBytes 4 h.e_version.toNat ++
  leBytes 8 h.e_entry.toNat ++
  leBytes 8 h.e_phoff.toNat ++
  leBytes 8 h.e_shoff.toNat ++
  leBytes 4 h.e_flags.toNat ++
  leBytes 2 h.e_ehsize.toNat ++
  leBytes 2 h.e_phentsize.toNat ++
  leBytes 2 h.e_phnum.toNat ++
  leBytes 2 h.e_shentsize.toNat ++
  leBytes 2 h.e_shnum.toNat ++
  leBytes 2 h.e_shstrndx.toNat

private def validIdent : EIdent where
  ei_mag0 := ELFMAG0
  ei_mag1 := ELFMAG1
  ei_mag2 := ELFMAG2
  ei_mag3 := ELFMAG3
  ei_class := ELFCLASS64
  ei_data := ELFDATA2LSB
  ei_version := EV_CURRENT
  ei_osabi := ELFOSABI_GNU
  ei_abiversion := 0
  ei_pad0 := 0
  ei_pad1 := 0
  ei_pad2 := 0
  ei_pad3 := 0
  ei_pad4 := 0
  ei_pad5 := 0
  ei_pad6 := 0

/-- A valid strict ELF64 little-endian Linux/GNU x86-64 executable header. -/
private def validEhdr : RawEhdr where
  e_ident := validIdent
  e_type := ET_EXEC
  e_machine := EM_X86_64
  e_version := BitVec.ofNat 32 1
  e_entry := BitVec.ofNat 64 0x401000
  e_phoff := BitVec.ofNat 64 64
  e_shoff := BitVec.ofNat 64 0x2000
  e_flags := BitVec.ofNat 32 0
  e_ehsize := BitVec.ofNat 16 64
  e_phentsize := BitVec.ofNat 16 56
  e_phnum := BitVec.ofNat 16 4
  e_shentsize := BitVec.ofNat 16 64
  e_shnum := BitVec.ofNat 16 12
  e_shstrndx := BitVec.ofNat 16 11

private def validEhdrList : List UInt8 := encodeRawEhdrList validEhdr
private def validEhdrVec : ByteVec 64 := ByteVec.ofListLE validEhdrList (by decide)
private def validEhdrByteArray : ByteArray := validEhdrVec.toByteArray

/-- Malformed strict header #1: bad magic (`0x00` in `ei_mag0`). Still raw-readable. -/
private def badMagicEhdr : RawEhdr :=
  { validEhdr with e_ident := { validIdent with ei_mag0 := 0x00 } }

private def badMagicList : List UInt8 := encodeRawEhdrList badMagicEhdr
private def badMagicVec : ByteVec 64 := ByteVec.ofListLE badMagicList (by decide)
private def badMagicByteArray : ByteArray := badMagicVec.toByteArray

/-- Malformed strict header #2: SysV OSABI (`0`) instead of Linux/GNU (`3`). Still raw-readable. -/
private def sysvOsabiEhdr : RawEhdr :=
  { validEhdr with e_ident := { validIdent with ei_osabi := ELFOSABI_SYSV } }

private def sysvOsabiVec : ByteVec 64 := ByteVec.ofListLE (encodeRawEhdrList sysvOsabiEhdr) (by decide)

/-- Malformed x86-64 header #3: Linux/GNU AArch64 (`e_machine = 183`). Rejected by
`elf64EhdrX86_64`, accepted by `elf64Ehdr` and `elf64EhdrLinuxGnu 183`. -/
private def aarch64Ehdr : RawEhdr :=
  { validEhdr with e_machine := BitVec.ofNat 16 183 }

private def aarch64Vec : ByteVec 64 := ByteVec.ofListLE (encodeRawEhdrList aarch64Ehdr) (by decide)

/-! ## Exact-width decoding across all four byte sources (`List`, `ByteArray`, `PackedBytes`, `ByteVec`) -/

example : elf64Ehdr.exactList validEhdrList = .ok validEhdr := by rfl
example : elf64Ehdr.exactByteArray validEhdrByteArray = .ok validEhdr := by rfl
example : elf64Ehdr.exactPacked (ByteVec.pack validEhdrVec) = .ok validEhdr := by rfl
example : elf64Ehdr.exactVec validEhdrVec = .ok validEhdr := by rfl

example : (elf64EhdrX86_64.exactList validEhdrList).map (fun v => v.1.1.1.1) = .ok validEhdr := by
  rfl
example : (elf64EhdrX86_64.exactByteArray validEhdrByteArray).map (fun v => v.1.1.1.1) =
    .ok validEhdr := by rfl
example : (elf64EhdrX86_64.exactPacked (ByteVec.pack validEhdrVec)).map (fun v => v.1.1.1.1) =
    .ok validEhdr := by rfl
example : (elf64EhdrX86_64.exactVec validEhdrVec).map (fun v => v.1.1.1.1) = .ok validEhdr := by
  rfl

example : ((elf64EhdrLinuxGnu EM_X86_64).exactVec validEhdrVec).map Subtype.val =
    .ok validEhdr := by rfl

/-! ## Prefix / suffix decoding with actual suffix across all four sources -/

private def suffixVec : ByteVec 2 := ByteVec.ofNatWrap 2 0xBEEF
private def ehdrWithSuffixVec : ByteVec 66 := ByteVec.join validEhdrVec suffixVec
private def ehdrWithSuffixList : List UInt8 := validEhdrList ++ [0xEF, 0xBE]
private def ehdrWithSuffixByteArray : ByteArray := validEhdrByteArray ++ ⟨#[0xEF, 0xBE]⟩

example : elf64Ehdr.decodePrefixVec ehdrWithSuffixVec = .ok (validEhdr, suffixVec) := by rfl

example : elf64Ehdr.decodePrefixPacked (ByteVec.pack ehdrWithSuffixVec) =
    .ok (validEhdr, ByteVec.pack suffixVec) := by rfl

example : elf64Ehdr.decodePrefixList ehdrWithSuffixList =
    .ok (validEhdr, [0xEF, 0xBE]) := by rfl

example : elf64Ehdr.decodePrefixByteArray ehdrWithSuffixByteArray =
    .ok (validEhdr, ⟨#[0xEF, 0xBE]⟩) := by rfl

example : (elf64EhdrX86_64.decodePrefixByteArray ehdrWithSuffixByteArray).map
    (fun (v, rest) => (v.1.1.1.1, rest)) = .ok (validEhdr, ⟨#[0xEF, 0xBE]⟩) := by rfl

/-! ## Prefix-like `Header.parseLE` / `parseStrict` vs. exact framing -/

-- On 66 bytes (64-byte header + 2-byte suffix), `parseLE` and `parseStrict` still succeed,
-- matching `decodePrefixByteArray`, while `exactByteArray` rejects with `Error.tooLong 66 64`.
example : parseLE ehdrWithSuffixByteArray = some validEhdr := by rfl
example : (parseStrict ehdrWithSuffixByteArray).map (fun v => v.1.1.1.1) = some validEhdr := by rfl
example : elf64Ehdr.exactByteArray ehdrWithSuffixByteArray = .error (.tooLong 66 64) := by rfl
example : elf64EhdrX86_64.exactByteArray ehdrWithSuffixByteArray = .error (.tooLong 66 64) := by rfl

/-! ## Malformed strict headers remain raw-readable -/

example : elf64Ehdr.exactVec badMagicVec = .ok badMagicEhdr := by rfl
example : elf64EhdrX86_64.exactVec badMagicVec = .error .invalid := by rfl
example : elf64EhdrX86_64.decodePrefixByteArray (badMagicByteArray ++ ⟨#[0xAA]⟩) =
    .error .invalid := by rfl

example : elf64Ehdr.exactVec sysvOsabiVec = .ok sysvOsabiEhdr := by rfl
example : elf64EhdrX86_64.exactVec sysvOsabiVec = .error .invalid := by rfl

example : elf64Ehdr.exactVec aarch64Vec = .ok aarch64Ehdr := by rfl
example : elf64EhdrX86_64.exactVec aarch64Vec = .error .invalid := by rfl
example : ((elf64EhdrLinuxGnu (BitVec.ofNat 16 183)).exactVec aarch64Vec).map Subtype.val =
    .ok aarch64Ehdr := by rfl

/-! ## Agreed error precedence on truncation and extra input -/

-- Length errors take precedence over profile rejection on `elf64EhdrX86_64`.
example : elf64EhdrX86_64.exactList (badMagicList.take 63) = .error (.tooShort 63 64) := by rfl
example : elf64EhdrX86_64.exactByteArray (badMagicByteArray.extract 0 63) =
    .error (.tooShort 63 64) := by rfl
example : elf64EhdrX86_64.exactByteArray (badMagicByteArray ++ ⟨#[0x00]⟩) =
    .error (.tooLong 65 64) := by rfl
example : elf64EhdrX86_64.decodePrefixByteArray (badMagicByteArray.extract 0 63) =
    .error (.tooShort 63 64) := by rfl

/-! ## Process memory reads (readable returning 64 consumed, out-of-bounds, non-readable) -/

private def ehdrMemory : Silmaril.Process.Memory :=
  { regions := [{ base := 0x400000, size := 66, permissions := ⟨true, false, false⟩ }]
    bytes := Silmaril.Process.Memory.install ∅ 0x400000
      (ehdrWithSuffixList.map UInt8.toBitVec) }

private theorem ehdrMemory_readBytes_64 :
    ehdrMemory.readBytes 0x400000 64 = some (validEhdrList.map UInt8.toBitVec) := by
  have hLen : (validEhdrList.map UInt8.toBitVec).length = 64 := rfl
  have hCheck : ehdrMemory.checkSpan .read 0x400000 64 = true := by
    simp [ehdrMemory, Silmaril.Process.Memory.checkSpan, Silmaril.Process.Memory.permits,
      Silmaril.Process.Region.Contains, Silmaril.Process.Permissions.allows,
      Silmaril.Process.addressLimit]
    omega
  have hBack : Silmaril.Process.Memory.readBacking ehdrMemory.bytes 0x400000 64 =
      some (validEhdrList.map UInt8.toBitVec) := by
    rw [← hLen]
    apply Silmaril.Process.Memory.readBacking_eq
    intro i hi
    have hiAll : i < (ehdrWithSuffixList.map UInt8.toBitVec).length := by
      simp [ehdrWithSuffixList] at hi ⊢; omega
    have hGet := Silmaril.Process.Memory.install_get ∅ 0x400000
      (ehdrWithSuffixList.map UInt8.toBitVec) i hiAll
    simpa [ehdrMemory, ehdrWithSuffixList, List.getElem_append_left hi] using hGet
  simp [Silmaril.Process.Memory.readBytes, Silmaril.Process.Memory.readWith, hCheck, hBack]

example : elf64Ehdr.readMemory ehdrMemory 0x400000 = .ok (validEhdr, 64) := by
  rw [Decoder.readMemory_eq_ok_iff]
  exact ⟨rfl, validEhdrList.map UInt8.toBitVec, ehdrMemory_readBytes_64, rfl⟩

private def validX86_64 : X86_64Ehdr :=
  ⟨⟨⟨⟨validEhdr, by decide⟩, by decide⟩, by decide⟩, by decide⟩

example : elf64EhdrX86_64.readMemory ehdrMemory 0x400000 = .ok (validX86_64, 64) := by
  rw [Decoder.readMemory_eq_ok_iff]
  exact ⟨rfl, validEhdrList.map UInt8.toBitVec, ehdrMemory_readBytes_64, rfl⟩

example : elf64Ehdr.readMemory ehdrMemory 0x400004 = .error .memoryUnavailable := by
  have hCheck : ehdrMemory.checkSpan .read 0x400004 64 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Silmaril.Process.Memory.checkSpan_iff] at h
    have h62 := h.2.2 62 (by omega)
    simp [ehdrMemory, Silmaril.Process.Memory.permits, Silmaril.Process.Region.Contains,
      Silmaril.Process.Permissions.allows] at h62
  simp [Decoder.readMemory, elf64Ehdr, Decoder.total, headerSize,
    Silmaril.Process.Memory.readBytes, Silmaril.Process.Memory.readWith, hCheck]

private def nonReadableEhdrMemory : Silmaril.Process.Memory :=
  { regions := [{ base := 0x400000, size := 64, permissions := ⟨false, true, false⟩ }]
    bytes := Silmaril.Process.Memory.install ∅ 0x400000
      (validEhdrList.map UInt8.toBitVec) }

example : elf64Ehdr.readMemory nonReadableEhdrMemory 0x400000 = .error .memoryUnavailable := by
  have hCheck : nonReadableEhdrMemory.checkSpan .read 0x400000 64 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Silmaril.Process.Memory.checkSpan_iff] at h
    have h0 := h.2.2 0 (by omega)
    simp [nonReadableEhdrMemory, Silmaril.Process.Memory.permits,
      Silmaril.Process.Permissions.allows] at h0
  simp [Decoder.readMemory, elf64Ehdr, Decoder.total, headerSize,
    Silmaril.Process.Memory.readBytes, Silmaril.Process.Memory.readWith, hCheck]

/-! ## Combined entry point smoke check (`Silmaril.Elf.CAbi.Adapters`) -/

example : elf64Nhdr.width = 12 ∧ elf64Sym.width = 24 ∧ elf64Ehdr.width = 64 ∧
    elf64EhdrX86_64.width = 64 := ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Elf.CAbi.Adapters.Header.Tests
