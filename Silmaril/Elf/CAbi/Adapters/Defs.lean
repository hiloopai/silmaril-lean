module

public import Silmaril.Elf.CAbi.Parsing.Defs
public import Silmaril.Elf.CAbi.Records.Defs

/-! # Fixed-width source adapters for ELF64 C ABI records

This module connects the shipped ELF64 C ABI record codecs in
`Silmaril.Elf.CAbi.Records` (`Elf64_Sym`, `Elf64_Rel`, `Elf64_Rela`, `Elf64_Nhdr`)
to the generic fixed-width source adapters in `Silmaril.Elf.CAbi.Parsing`.

## Bridge boundary

`Silmaril.Elf.CAbi.Records` decodes from `KBytes` via little-endian bit shifts on
packed leaves. Because `ByteVec n` is `BitVec (n * 8)`, `toKBytes` wraps its native
`Nat` payload directly as `KBytes.leaf n bytes.toNat` with zero list copies and
zero duplication of the record field layouts. The raw record decoders are total on
exact-width inputs; profile validation (such as `GenericSymbolProfile`) is layered
separately through `Decoder.refine`.
-/

@[expose] public section

namespace Silmaril.Elf.CAbi.Adapters

open Silmaril Silmaril.Elf.CAbi.Parsing Silmaril.Elf.CAbi.Records

/-- Wrap a fixed-width `ByteVec` as a single `KBytes.leaf` without copying through a list. -/
def toKBytes {n : Nat} (bytes : ByteVec n) : KBytes :=
  KBytes.leaf n bytes.toNat

/-- Read the low `width` bytes of a `KBytes` value directly into a `ByteVec`. -/
def ofKBytes (width : Nat) (bytes : KBytes) : ByteVec width :=
  ByteVec.ofNatWrap width (bytes.read 0 width)

/-- Raw total fixed-width decoder for `Elf64_Sym` (24 bytes), bridged to `Elf64_Sym.decode`. -/
def elf64Sym : Decoder Elf64_Sym where
  width := Elf64_Sym.byteSize
  decode bytes := Elf64_Sym.decode (toKBytes bytes) 0

/-- Raw total fixed-width decoder for `Elf64_Rel` (16 bytes), bridged to `Elf64_Rel.decode`. -/
def elf64Rel : Decoder Elf64_Rel where
  width := Elf64_Rel.byteSize
  decode bytes := Elf64_Rel.decode (toKBytes bytes) 0

/-- Raw total fixed-width decoder for `Elf64_Rela` (24 bytes), bridged to `Elf64_Rela.decode`. -/
def elf64Rela : Decoder Elf64_Rela where
  width := Elf64_Rela.byteSize
  decode bytes := Elf64_Rela.decode (toKBytes bytes) 0

/-- Raw total fixed-width decoder for `Elf64_Nhdr` (12 bytes), bridged to `Elf64_Nhdr.decode`. -/
def elf64Nhdr : Decoder Elf64_Nhdr where
  width := Elf64_Nhdr.byteSize
  decode bytes := Elf64_Nhdr.decode (toKBytes bytes) 0

/-- Generic ELF64 ABI symbol profile: `st_info` binding and type decode to known
generic ABI constants, `st_other` visibility is known, and the reserved upper six
bits of `st_other` are zero. Unknown or processor-specific symbols still decode
under `elf64Sym` and are rejected only by this separate profile layer. -/
def GenericSymbolProfile (sym : Elf64_Sym) : Prop :=
  (SymbolBinding.ofRaw (stInfoBinding sym.st_info)).isSome = true ∧
  (SymbolType.ofRaw (stInfoType sym.st_info)).isSome = true ∧
  (SymbolVisibility.ofRaw (stOtherVisibility sym.st_other)).isSome = true ∧
  sym.st_other.toNat / 4 = 0

instance (sym : Elf64_Sym) : Decidable (GenericSymbolProfile sym) := by
  unfold GenericSymbolProfile
  infer_instance

/-- Profile-validated `Elf64_Sym` decoder returning a symbol carrying its profile proof. -/
def elf64SymGeneric : Decoder { sym : Elf64_Sym // GenericSymbolProfile sym } :=
  elf64Sym.refine GenericSymbolProfile

end Silmaril.Elf.CAbi.Adapters
