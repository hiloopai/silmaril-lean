module

public import Silmaril.Prelude.Bytes.Defs
public import Init.Data.UInt
public import Silmaril.Elf.CAbi.Records.Constants

/-!
# ELF64 C ABI fixed records

This module models the fixed-width declarations from `<elf.h>` as raw fields.  The
wire representation is ELF64 little-endian by default.  Unknown numeric values
remain in the raw fields and are never replaced by an enum default.

The field order and widths follow the Linux ELF ABI declarations and the ELF
manual, https://man7.org/linux/man-pages/man5/elf.5.html.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Records

abbrev Bytes := Silmaril.KBytes

/-- A raw `Elf64_Sym`, 24 bytes in C declaration order. -/
structure Elf64_Sym where
  st_name : UInt32
  st_info : UInt8
  st_other : UInt8
  st_shndx : UInt16
  st_value : UInt64
  st_size : UInt64
  deriving DecidableEq, Repr

/-- A raw `Elf64_Rel`, with an implicit addend in the relocated field. -/
structure Elf64_Rel where
  r_offset : UInt64
  r_info : UInt64
  deriving DecidableEq, Repr

/-- A raw `Elf64_Rela`, with an explicit signed addend. -/
structure Elf64_Rela where
  r_offset : UInt64
  r_info : UInt64
  r_addend : Int64
  deriving DecidableEq, Repr

/-- A raw `Elf64_Nhdr`.  Its name and descriptor payloads follow separately. -/
structure Elf64_Nhdr where
  n_namesz : UInt32
  n_descsz : UInt32
  n_type : UInt32
  deriving DecidableEq, Repr

namespace Wire

/-- A leaf holding the low `width` bytes of a little-endian field. -/
def field (width : Nat) (value : Nat) : Bytes := .leaf width value

def u8 (value : UInt8) : Bytes := field 1 value.toNat
def u16 (value : UInt16) : Bytes := field 2 value.toNat
def u32 (value : UInt32) : Bytes := field 4 value.toNat
def u64 (value : UInt64) : Bytes := field 8 value.toNat
def i64 (value : Int64) : Bytes := u64 value.toUInt64

def readU8 (bytes : Bytes) (offset : Nat) : Option UInt8 :=
  (bytes.readLE offset 1).map UInt8.ofNat

def readU16 (bytes : Bytes) (offset : Nat) : Option UInt16 :=
  (bytes.readLE offset 2).map UInt16.ofNat

def readU32 (bytes : Bytes) (offset : Nat) : Option UInt32 :=
  (bytes.readLE offset 4).map UInt32.ofNat

def readU64 (bytes : Bytes) (offset : Nat) : Option UInt64 :=
  (bytes.readLE offset 8).map UInt64.ofNat

def readI64 (bytes : Bytes) (offset : Nat) : Option Int64 :=
  (readU64 bytes offset).map Int64.ofUInt64

end Wire

namespace Elf64_Sym

def byteSize : Nat := 24

def encode (value : Elf64_Sym) : Bytes :=
  Wire.u32 value.st_name ++ Wire.u8 value.st_info ++ Wire.u8 value.st_other ++
    Wire.u16 value.st_shndx ++ Wire.u64 value.st_value ++ Wire.u64 value.st_size

def decode (bytes : Bytes) (offset : Nat := 0) : Option Elf64_Sym := do
  let st_name ← Wire.readU32 bytes offset
  let st_info ← Wire.readU8 bytes (offset + 4)
  let st_other ← Wire.readU8 bytes (offset + 5)
  let st_shndx ← Wire.readU16 bytes (offset + 6)
  let st_value ← Wire.readU64 bytes (offset + 8)
  let st_size ← Wire.readU64 bytes (offset + 16)
  pure { st_name, st_info, st_other, st_shndx, st_value, st_size }

end Elf64_Sym

namespace Elf64_Rel

def byteSize : Nat := 16

def encode (value : Elf64_Rel) : Bytes := Wire.u64 value.r_offset ++ Wire.u64 value.r_info

def decode (bytes : Bytes) (offset : Nat := 0) : Option Elf64_Rel := do
  let r_offset ← Wire.readU64 bytes offset
  let r_info ← Wire.readU64 bytes (offset + 8)
  pure { r_offset, r_info }

end Elf64_Rel

namespace Elf64_Rela

def byteSize : Nat := 24

def encode (value : Elf64_Rela) : Bytes :=
  Wire.u64 value.r_offset ++ Wire.u64 value.r_info ++ Wire.i64 value.r_addend

def decode (bytes : Bytes) (offset : Nat := 0) : Option Elf64_Rela := do
  let r_offset ← Wire.readU64 bytes offset
  let r_info ← Wire.readU64 bytes (offset + 8)
  let r_addend ← Wire.readI64 bytes (offset + 16)
  pure { r_offset, r_info, r_addend }

end Elf64_Rela

namespace Elf64_Nhdr

def byteSize : Nat := 12

def encode (value : Elf64_Nhdr) : Bytes :=
  Wire.u32 value.n_namesz ++ Wire.u32 value.n_descsz ++ Wire.u32 value.n_type

def decode (bytes : Bytes) (offset : Nat := 0) : Option Elf64_Nhdr := do
  let n_namesz ← Wire.readU32 bytes offset
  let n_descsz ← Wire.readU32 bytes (offset + 4)
  let n_type ← Wire.readU32 bytes (offset + 8)
  pure { n_namesz, n_descsz, n_type }

end Elf64_Nhdr

/-- Symbol binding values with generic ABI semantics. -/
inductive SymbolBinding where
  | local
  | global
  | weak
  | gnuUnique
  deriving DecidableEq, Repr

def SymbolBinding.raw : SymbolBinding → UInt8
  | .local => 0
  | .global => 1
  | .weak => 2
  | .gnuUnique => 10

def SymbolBinding.ofRaw (value : UInt8) : Option SymbolBinding :=
  match value.toNat with
  | 0 => some .local
  | 1 => some .global
  | 2 => some .weak
  | 10 => some .gnuUnique
  | _ => none

/-- Symbol type values with generic ABI semantics. -/
inductive SymbolType where
  | noType
  | object
  | function
  | section
  | file
  | common
  | tls
  | gnuIndirectFunction
  deriving DecidableEq, Repr

def SymbolType.raw : SymbolType → UInt8
  | .noType => 0
  | .object => 1
  | .function => 2
  | .section => 3
  | .file => 4
  | .common => 5
  | .tls => 6
  | .gnuIndirectFunction => 10

def SymbolType.ofRaw (value : UInt8) : Option SymbolType :=
  match value.toNat with
  | 0 => some .noType
  | 1 => some .object
  | 2 => some .function
  | 3 => some .section
  | 4 => some .file
  | 5 => some .common
  | 6 => some .tls
  | 10 => some .gnuIndirectFunction
  | _ => none

/-- Symbol visibility values in the low two bits of `st_other`. -/
inductive SymbolVisibility where
  | default
  | internal
  | hidden
  | «protected»
  deriving DecidableEq, Repr

def SymbolVisibility.raw : SymbolVisibility → UInt8
  | .default => 0
  | .internal => 1
  | .hidden => 2
  | .«protected» => 3

def SymbolVisibility.ofRaw (value : UInt8) : Option SymbolVisibility :=
  match value.toNat with
  | 0 => some .default
  | 1 => some .internal
  | 2 => some .hidden
  | 3 => some .«protected»
  | _ => none

/-- Extract the binding nibble from raw `st_info`. -/
def stInfoBinding (value : UInt8) : UInt8 := UInt8.ofNat (value.toNat / 16)

/-- Extract the type nibble from raw `st_info`. -/
def stInfoType (value : UInt8) : UInt8 := UInt8.ofNat (value.toNat % 16)

/-- Replace the binding nibble and retain the raw type nibble. -/
def setStInfoBinding (value binding : UInt8) : UInt8 :=
  UInt8.ofNat ((binding.toNat % 16) * 16 + value.toNat % 16)

/-- Replace the type nibble and retain the raw binding nibble. -/
def setStInfoType (value typ : UInt8) : UInt8 :=
  UInt8.ofNat ((value.toNat / 16) * 16 + typ.toNat % 16)

/-- Extract the low two visibility bits of raw `st_other`. -/
def stOtherVisibility (value : UInt8) : UInt8 := UInt8.ofNat (value.toNat % 4)

def setStOtherVisibility (value visibility : UInt8) : UInt8 :=
  UInt8.ofNat ((value.toNat / 4) * 4 + visibility.toNat % 4)

/-- The symbol index is the upper 32 bits of ELF64 `r_info`. -/
def rInfoSymbol (value : UInt64) : UInt32 := UInt32.ofNat (value.toNat / 2 ^ 32)

/-- The relocation code is the lower 32 bits of ELF64 `r_info`. -/
def rInfoType (value : UInt64) : UInt32 := UInt32.ofNat (value.toNat % 2 ^ 32)

/-- Join a 32-bit symbol index and relocation code without losing unknown codes. -/
def joinRInfo (symbol typ : UInt32) : UInt64 :=
  UInt64.ofNat (symbol.toNat * 2 ^ 32 + typ.toNat)

/-- `Elf64_Nhdr`'s fixed header is followed by separately padded name and descriptor payloads. -/
structure NotePayload where
  header : Elf64_Nhdr
  /-- Exactly `n_namesz` bytes, including any terminating NUL required by the producer. -/
  name : Bytes
  /-- Bytes between the name and descriptor, retained even when nonzero. -/
  namePadding : Bytes
  descriptor : Bytes
  /-- Bytes after the descriptor before the next 4-byte-aligned note. -/
  descriptorPadding : Bytes

/-- Number of padding bytes in the four-byte profile shown in elf(5). -/
def notePadding (length : Nat) : Nat := (4 - length % 4) % 4

def NotePayload.WellFormed (payload : NotePayload) : Prop :=
  payload.name.len = payload.header.n_namesz.toNat ∧
  payload.descriptor.len = payload.header.n_descsz.toNat ∧
  payload.namePadding.len = notePadding payload.name.len ∧
  payload.descriptorPadding.len = notePadding payload.descriptor.len

instance (payload : NotePayload) : Decidable payload.WellFormed := by
  unfold NotePayload.WellFormed
  infer_instance

def NotePayload.paddedSize (payload : NotePayload) : Nat :=
  Elf64_Nhdr.byteSize + payload.name.len + payload.namePadding.len + payload.descriptor.len +
    payload.descriptorPadding.len

/-- Decode one note in the four-byte padding profile from elf(5). The caller supplies
a buffer bounded to the note area, and selects this profile from the enclosing format.
The name and descriptor are opaque byte spans. The returned offset is buffer-relative. -/
def NotePayload.decodeAligned4 (bytes : Bytes) (offset : Nat := 0) :
    Option (NotePayload × Nat) := do
  let header ← Elf64_Nhdr.decode bytes offset
  let nameStart := offset + Elf64_Nhdr.byteSize
  let nameEnd := nameStart + header.n_namesz.toNat
  let namePad := notePadding header.n_namesz.toNat
  let descStart := nameEnd + namePad
  let descEnd := descStart + header.n_descsz.toNat
  let descPad := notePadding header.n_descsz.toNat
  let next := descEnd + descPad
  guard (next ≤ bytes.len)
  pure ({ header
          name := bytes.slice nameStart header.n_namesz.toNat
          namePadding := bytes.slice nameEnd namePad
          descriptor := bytes.slice descStart header.n_descsz.toNat
          descriptorPadding := bytes.slice descEnd descPad }, next)

/-- The physical bytes of the header, payload and padding. -/
def NotePayload.encode (payload : NotePayload) : Bytes :=
  payload.header.encode ++ payload.name ++ payload.namePadding ++ payload.descriptor ++
    payload.descriptorPadding

/-- Select an entry from a declared fixed-width table. The whole table must fit in
the buffer and hold an integral number of entries. `byteLength` comes from table
metadata, and the typed entry points supply the C ABI stride. -/
def readTableEntry {α : Type} (decode : Bytes → Nat → Option α) (stride : Nat) (bytes : Bytes)
    (base byteLength index : Nat) : Option α := do
  guard (base + byteLength ≤ bytes.len ∧ byteLength % stride = 0 ∧ index < byteLength / stride)
  decode bytes (base + index * stride)

def Elf64_Sym.tableEntry (bytes : Bytes) (base byteLength index : Nat) : Option Elf64_Sym :=
  readTableEntry (fun b o => Elf64_Sym.decode b o) Elf64_Sym.byteSize bytes base byteLength index

def Elf64_Rel.tableEntry (bytes : Bytes) (base byteLength index : Nat) : Option Elf64_Rel :=
  readTableEntry (fun b o => Elf64_Rel.decode b o) Elf64_Rel.byteSize bytes base byteLength index

def Elf64_Rela.tableEntry (bytes : Bytes) (base byteLength index : Nat) : Option Elf64_Rela :=
  readTableEntry (fun b o => Elf64_Rela.decode b o) Elf64_Rela.byteSize bytes base byteLength index

end Silmaril.Elf.CAbi.Records
