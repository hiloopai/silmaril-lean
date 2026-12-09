module

import Silmaril.Elf.CAbi.Adapters.Thms

/-! # Executable and kernel-reduced tests for ELF64 C ABI record adapters -/

@[expose] public section

namespace Silmaril.Elf.CAbi.Adapters.Tests

open Silmaril Silmaril.Elf.CAbi.Parsing Silmaril.Elf.CAbi.Records Silmaril.Elf.CAbi.Adapters

private def sampleNhdr : Elf64_Nhdr :=
  { n_namesz := 4, n_descsz := 8, n_type := 0xABCD }

private def sampleNhdrVec : ByteVec 12 :=
  ofKBytes 12 (Elf64_Nhdr.encode sampleNhdr)

private def sampleNhdrList : List UInt8 :=
  sampleNhdrVec.toListLE

private def sampleNhdrByteArray : ByteArray :=
  sampleNhdrVec.toByteArray

private def sampleRel : Elf64_Rel :=
  { r_offset := 0x20, r_info := joinRInfo 12 7 }

private def sampleRelVec : ByteVec 16 :=
  ofKBytes 16 (Elf64_Rel.encode sampleRel)

private def sampleRela : Elf64_Rela :=
  { r_offset := 0x20, r_info := joinRInfo 12 7, r_addend := Int64.ofInt (-4) }

private def sampleRelaVec : ByteVec 24 :=
  ofKBytes 24 (Elf64_Rela.encode sampleRela)

/-- A valid generic ABI symbol: `STB_GLOBAL` (1), `STT_FUNC` (2), `STV_DEFAULT` (0). -/
private def validSym : Elf64_Sym :=
  { st_name := 7, st_info := 0x12, st_other := 0x00, st_shndx := 3,
    st_value := 0x401000, st_size := 42 }

private def validSymVec : ByteVec 24 :=
  ofKBytes 24 (Elf64_Sym.encode validSym)

/-- Malformed profile #1: unknown binding/type nibbles (`0x99`). -/
private def unknownInfoSym : Elf64_Sym :=
  { validSym with st_info := 0x99 }

private def unknownInfoSymVec : ByteVec 24 :=
  ofKBytes 24 (Elf64_Sym.encode unknownInfoSym)

/-- Malformed profile #2: nonzero reserved upper bits in `st_other` (`0x80`). -/
private def reservedOtherSym : Elf64_Sym :=
  { validSym with st_other := 0x80 }

private def reservedOtherSymVec : ByteVec 24 :=
  ofKBytes 24 (Elf64_Sym.encode reservedOtherSym)

/-! ## Exact-width decoding across all four byte sources -/

example : elf64Nhdr.exactVec sampleNhdrVec = .ok sampleNhdr := by rfl
example : elf64Nhdr.exactPacked (ByteVec.pack sampleNhdrVec) = .ok sampleNhdr := by rfl
example : elf64Nhdr.exactList sampleNhdrList = .ok sampleNhdr := by rfl
example : elf64Nhdr.exactByteArray sampleNhdrByteArray = .ok sampleNhdr := by rfl

example : elf64Rel.exactVec sampleRelVec = .ok sampleRel := by rfl
example : elf64Rela.exactVec sampleRelaVec = .ok sampleRela := by rfl
example : elf64Sym.exactVec validSymVec = .ok validSym := by rfl
example : elf64Sym.exactByteArray validSymVec.toByteArray = .ok validSym := by rfl

/-! ## Exact-width extent errors (`tooShort`, `tooLong`) -/

example : elf64Nhdr.exactList (sampleNhdrList.take 11) = .error (.tooShort 11 12) := by rfl

example : elf64Nhdr.exactByteArray (sampleNhdrByteArray ++ ⟨#[0xFF]⟩) = .error (.tooLong 13 12) := by
  rfl

/-! ## Prefix / suffix decoding across sources -/

private def suffixVec : ByteVec 2 := ByteVec.ofNatWrap 2 0xBEEF

private def nhdrWithSuffixVec : ByteVec 14 := ByteVec.join sampleNhdrVec suffixVec

example : elf64Nhdr.decodePrefixVec nhdrWithSuffixVec = .ok (sampleNhdr, suffixVec) := by rfl

example : elf64Nhdr.decodePrefixPacked (ByteVec.pack nhdrWithSuffixVec) =
    .ok (sampleNhdr, ByteVec.pack suffixVec) := by rfl

example : elf64Nhdr.decodePrefixList (sampleNhdrList ++ [0xEF, 0xBE]) =
    .ok (sampleNhdr, [0xEF, 0xBE]) := by rfl

example : elf64Nhdr.decodePrefixByteArray (sampleNhdrByteArray ++ ⟨#[0xEF, 0xBE]⟩) =
    .ok (sampleNhdr, ⟨#[0xEF, 0xBE]⟩) := by rfl

example : elf64Sym.decodePrefixByteArray (validSymVec.toByteArray ++ ⟨#[0xAA, 0xBB]⟩) =
    .ok (validSym, ⟨#[0xAA, 0xBB]⟩) := by rfl

/-! ## Process memory reads (success and unavailable) -/

private def nhdrMemory : Silmaril.Process.Memory :=
  { regions := [{ base := 0x1000, size := 14, permissions := ⟨true, false, false⟩ }]
    bytes := Silmaril.Process.Memory.install ∅ 0x1000
      ((sampleNhdrList ++ [0xEF, 0xBE]).map UInt8.toBitVec) }

example : elf64Nhdr.readMemory nhdrMemory 0x1000 = .ok (sampleNhdr, 12) := by
  have hLen : (sampleNhdrList.map UInt8.toBitVec).length = 12 := rfl
  have hCheck : nhdrMemory.checkSpan .read 0x1000 12 = true := by
    simp [nhdrMemory, Silmaril.Process.Memory.checkSpan, Silmaril.Process.Memory.permits,
      Silmaril.Process.Region.Contains, Silmaril.Process.Permissions.allows,
      Silmaril.Process.addressLimit]
    omega
  have hBack : Silmaril.Process.Memory.readBacking nhdrMemory.bytes 0x1000 12 =
      some (sampleNhdrList.map UInt8.toBitVec) := by
    rw [← hLen]
    apply Silmaril.Process.Memory.readBacking_eq
    intro i hi
    have hiAll : i < ((sampleNhdrList ++ [0xEF, 0xBE]).map UInt8.toBitVec).length := by
      simp at hi ⊢; omega
    have hGet := Silmaril.Process.Memory.install_get ∅ 0x1000
      ((sampleNhdrList ++ [0xEF, 0xBE]).map UInt8.toBitVec) i hiAll
    simpa [nhdrMemory, List.getElem_append_left hi] using hGet
  have hRead : nhdrMemory.readBytes 0x1000 12 = some (sampleNhdrList.map UInt8.toBitVec) := by
    simp [Silmaril.Process.Memory.readBytes, Silmaril.Process.Memory.readWith, hCheck, hBack]
  rw [Decoder.readMemory_eq_ok_iff]
  exact ⟨rfl, sampleNhdrList.map UInt8.toBitVec, hRead, rfl⟩

example : elf64Nhdr.readMemory nhdrMemory 0x1004 = .error .memoryUnavailable := by
  have hCheck : nhdrMemory.checkSpan .read 0x1004 12 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Silmaril.Process.Memory.checkSpan_iff] at h
    have h10 := h.2.2 10 (by omega)
    simp [nhdrMemory, Silmaril.Process.Memory.permits, Silmaril.Process.Region.Contains,
      Silmaril.Process.Permissions.allows] at h10
  simp [Decoder.readMemory, elf64Nhdr, Elf64_Nhdr.byteSize,
    Silmaril.Process.Memory.readBytes, Silmaril.Process.Memory.readWith, hCheck]

private def nonReadableMemory : Silmaril.Process.Memory :=
  { regions := [{ base := 0x1000, size := 12, permissions := ⟨false, true, false⟩ }]
    bytes := Silmaril.Process.Memory.install ∅ 0x1000 (sampleNhdrList.map UInt8.toBitVec) }

example : elf64Nhdr.readMemory nonReadableMemory 0x1000 = .error .memoryUnavailable := by
  have hCheck : nonReadableMemory.checkSpan .read 0x1000 12 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Silmaril.Process.Memory.checkSpan_iff] at h
    have h0 := h.2.2 0 (by omega)
    simp [nonReadableMemory, Silmaril.Process.Memory.permits,
      Silmaril.Process.Permissions.allows] at h0
  simp [Decoder.readMemory, elf64Nhdr, Elf64_Nhdr.byteSize,
    Silmaril.Process.Memory.readBytes, Silmaril.Process.Memory.readWith, hCheck]

/-! ## Profile validation vs. total raw decoding -/

example : (elf64SymGeneric.exactVec validSymVec).map Subtype.val = .ok validSym := by rfl

example : (elf64SymGeneric.decodePrefixByteArray (validSymVec.toByteArray ++ ⟨#[0xCC]⟩)).map
    (fun (v, rest) => (v.val, rest)) = .ok (validSym, ⟨#[0xCC]⟩) := by rfl

-- Raw decoder succeeds on unknown `st_info` and preserves raw bits; profile rejects with `.invalid`.
example : elf64Sym.exactVec unknownInfoSymVec = .ok unknownInfoSym := by rfl
example : elf64SymGeneric.exactVec unknownInfoSymVec = .error .invalid := by rfl
example : elf64SymGeneric.decodePrefixByteArray (unknownInfoSymVec.toByteArray ++ ⟨#[0xCC]⟩) =
    .error .invalid := by rfl

-- Raw decoder succeeds on nonzero reserved `st_other` upper bits; profile rejects with `.invalid`.
example : elf64Sym.exactVec reservedOtherSymVec = .ok reservedOtherSym := by rfl
example : elf64SymGeneric.exactVec reservedOtherSymVec = .error .invalid := by rfl

-- Length errors take precedence over profile rejection on `elf64SymGeneric`.
example : elf64SymGeneric.exactByteArray (unknownInfoSymVec.toByteArray.extract 0 23) =
    .error (.tooShort 23 24) := by rfl

example : elf64SymGeneric.exactByteArray (unknownInfoSymVec.toByteArray ++ ⟨#[0x00]⟩) =
    .error (.tooLong 25 24) := by rfl

end Silmaril.Elf.CAbi.Adapters.Tests
