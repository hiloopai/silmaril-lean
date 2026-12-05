module

public import Silmaril.Elf.CAbi.Parsing.Defs
public import Silmaril.Elf.CAbi.Header.Defs

/-! # Fixed-width source adapters for the ELF64 file header (`Elf64_Ehdr`)

This module connects the shipped 64-byte ELF64 file header representation in
`Silmaril.Elf.CAbi.Header` (`RawEhdr`, `X86_64Ehdr`, `HasMagic`,
`HasClassDataVersion`, `HasLinuxAbi`, `IsX86_64`) to the generic fixed-width
`Decoder` framework in `Silmaril.Elf.CAbi.Parsing`.

## Raw vs. profile separation

* `elf64Ehdr` is a total 64-byte raw decoder built directly on `ByteVec 64`
  using `ByteVec.slice` (little-endian `BitVec.extractLsb'`), avoiding list
  copies on `ByteVec` and `PackedBytes` inputs.
* `validateX86_64` is a single reusable projection from `Header.RawEhdr` into
  the shipped `Header.X86_64Ehdr` proof subtype, matching `Header.parseStrict`
  without forking policy.
* `LinuxGnuMachineProfile machine` (and its `EM_X86_64` specialization
  `StrictX86_64Profile`) reuses `Header.HasMagic`, `Header.HasClassDataVersion`,
  and `Header.HasLinuxAbi` directly. `elf64EhdrX86_64` and `elf64EhdrLinuxGnu`
  layer these profiles separately on top of `elf64Ehdr`.

## Scope

This module models only the 64-byte ELF64 main file header and its
identification / Linux-GNU / machine profile. It does not check program or
section header table bounds or claim general ELF file validity.
-/

@[expose] public section

namespace Silmaril.Elf.CAbi.Adapters

open Silmaril Silmaril.Elf.CAbi.Parsing Silmaril.Elf.CAbi.Header

/-- Read a 1-byte `Header.Byte` at byte `offset` from a 64-byte `ByteVec`. -/
def readEhdrByte (bytes : ByteVec headerSize) (offset : Nat)
    (h : Span.Relative.Fits ⟨offset, 1⟩ headerSize := by decide) : Byte :=
  ByteVec.slice bytes ⟨offset, 1⟩ h

/-- Read a 2-byte little-endian `Elf64_Half` at byte `offset` from a 64-byte `ByteVec`. -/
def readEhdrHalf (bytes : ByteVec headerSize) (offset : Nat)
    (h : Span.Relative.Fits ⟨offset, 2⟩ headerSize := by decide) : Elf64_Half :=
  ByteVec.slice bytes ⟨offset, 2⟩ h

/-- Read a 4-byte little-endian `Elf64_Word` at byte `offset` from a 64-byte `ByteVec`. -/
def readEhdrWord (bytes : ByteVec headerSize) (offset : Nat)
    (h : Span.Relative.Fits ⟨offset, 4⟩ headerSize := by decide) : Elf64_Word :=
  ByteVec.slice bytes ⟨offset, 4⟩ h

/-- Read an 8-byte little-endian `Elf64_Addr` / `Elf64_Off` at byte `offset` from a 64-byte `ByteVec`. -/
def readEhdrWide (bytes : ByteVec headerSize) (offset : Nat)
    (h : Span.Relative.Fits ⟨offset, 8⟩ headerSize := by decide) : Elf64_Addr :=
  ByteVec.slice bytes ⟨offset, 8⟩ h

/-- Total zero-copy 16-byte `EIdent` decoder from a 64-byte header `ByteVec`. -/
def decodeEIdent (bytes : ByteVec headerSize) : EIdent where
  ei_mag0 := readEhdrByte bytes 0
  ei_mag1 := readEhdrByte bytes 1
  ei_mag2 := readEhdrByte bytes 2
  ei_mag3 := readEhdrByte bytes 3
  ei_class := readEhdrByte bytes 4
  ei_data := readEhdrByte bytes 5
  ei_version := readEhdrByte bytes 6
  ei_osabi := readEhdrByte bytes 7
  ei_abiversion := readEhdrByte bytes 8
  ei_pad0 := readEhdrByte bytes 9
  ei_pad1 := readEhdrByte bytes 10
  ei_pad2 := readEhdrByte bytes 11
  ei_pad3 := readEhdrByte bytes 12
  ei_pad4 := readEhdrByte bytes 13
  ei_pad5 := readEhdrByte bytes 14
  ei_pad6 := readEhdrByte bytes 15

/-- Total zero-copy 64-byte raw `Elf64_Ehdr` decoder on `ByteVec 64`. -/
def decodeRawEhdr (bytes : ByteVec headerSize) : RawEhdr where
  e_ident := decodeEIdent bytes
  e_type := readEhdrHalf bytes 16
  e_machine := readEhdrHalf bytes 18
  e_version := readEhdrWord bytes 20
  e_entry := readEhdrWide bytes 24
  e_phoff := readEhdrWide bytes 32
  e_shoff := readEhdrWide bytes 40
  e_flags := readEhdrWord bytes 48
  e_ehsize := readEhdrHalf bytes 52
  e_phentsize := readEhdrHalf bytes 54
  e_phnum := readEhdrHalf bytes 56
  e_shentsize := readEhdrHalf bytes 58
  e_shnum := readEhdrHalf bytes 60
  e_shstrndx := readEhdrHalf bytes 62

/-- Raw total fixed-width decoder for `Elf64_Ehdr` (64 bytes). Succeeds on any
64-byte input regardless of ELF magic, ABI, or machine fields. -/
def elf64Ehdr : Decoder RawEhdr :=
  Decoder.total headerSize decodeRawEhdr

/-- Strict ELF64 little-endian Linux/GNU header profile for a chosen `e_machine`,
reusing `HasMagic`, `HasClassDataVersion`, and `HasLinuxAbi` directly from
`Silmaril.Elf.CAbi.Header`. -/
def LinuxGnuMachineProfile (machine : Elf64_Half) (h : RawEhdr) : Prop :=
  HasMagic h ∧ HasClassDataVersion h ∧ HasLinuxAbi h ∧ h.e_machine = machine

instance (machine : Elf64_Half) (h : RawEhdr) :
    Decidable (LinuxGnuMachineProfile machine h) := by
  unfold LinuxGnuMachineProfile
  infer_instance

/-- The strict x86-64 Linux/GNU profile matching `Header.parseStrict` and `Header.X86_64Ehdr`. -/
abbrev StrictX86_64Profile (h : RawEhdr) : Prop :=
  LinuxGnuMachineProfile EM_X86_64 h

/-- Reusable strict validation projection from `RawEhdr` into the shipped nested
proof subtype `Header.X86_64Ehdr`. Matches the validation stage of `Header.parseStrict`. -/
def validateX86_64 (h : RawEhdr) : Option X86_64Ehdr :=
  if p : HasMagic h then
    if q : HasClassDataVersion h then
      if r : HasLinuxAbi h then
        if s : IsX86_64 h then some ⟨⟨⟨⟨h, p⟩, q⟩, r⟩, s⟩ else none
      else none
    else none
  else none

/-- Profile-validated ELF64 x86-64 Linux/GNU header decoder returning the shipped
`Header.X86_64Ehdr` subtype. -/
def elf64EhdrX86_64 : Decoder X86_64Ehdr :=
  elf64Ehdr.map? validateX86_64

/-- Profile-validated ELF64 Linux/GNU header decoder parameterized by `e_machine`. -/
def elf64EhdrLinuxGnu (machine : Elf64_Half) :
    Decoder { h : RawEhdr // LinuxGnuMachineProfile machine h } :=
  elf64Ehdr.refine (LinuxGnuMachineProfile machine)

end Silmaril.Elf.CAbi.Adapters
