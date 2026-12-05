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

/-- A raw `Elf64_Dyn`, 16 bytes: the signed `Elf64_Sxword d_tag`, then the 8-byte union
`d_un` of `Elf64_Xword d_val` and `Elf64_Addr d_ptr`. The union is kept as its raw storage;
`d_val` and `d_ptr` are the two readings, selected by the tag. -/
structure Elf64_Dyn where
  d_tag : Int64
  d_un : UInt64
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

namespace Elf64_Dyn

def byteSize : Nat := 16

def encode (value : Elf64_Dyn) : Bytes := Wire.i64 value.d_tag ++ Wire.u64 value.d_un

def decode (bytes : Bytes) (offset : Nat := 0) : Option Elf64_Dyn := do
  let d_tag ← Wire.readI64 bytes offset
  let d_un ← Wire.readU64 bytes (offset + 8)
  pure { d_tag, d_un }

end Elf64_Dyn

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
  /-- Bytes after the descriptor before the next aligned note (4-byte in `WellFormed` and
  `decodeAligned4`; the declared alignment in `WellFormedAt` and `decodeAligned`). -/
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

/-- The note alignment a container declares. Linux and binutils accept 4 and 8 for ELF64
notes, both with the 12-byte `Elf64_Nhdr`. The value comes from the enclosing section's
`sh_addralign` or segment's `p_align`; it is not a property of the note bytes, and nothing
here infers it. -/
inductive NoteAlign where
  | four
  | eight
  deriving DecidableEq, Repr

def NoteAlign.bytes : NoteAlign → Nat
  | .four => 4
  | .eight => 8

/-- binutils' reading of a declared alignment (`readelf`'s `process_notes_at`): values below
4 are treated as 4, 4 and 8 are accepted, and any other value is rejected. -/
def NoteAlign.ofDeclared (align : Nat) : Option NoteAlign :=
  if align < 4 ∨ align = 4 then some .four
  else if align = 8 then some .eight
  else none

/-- Bytes needed to round `position` up to a multiple of `align`. -/
def alignPadding (align : NoteAlign) (position : Nat) : Nat :=
  (align.bytes - position % align.bytes) % align.bytes

/-- The descriptor's offset from the start of the note: binutils'
`ELF_NOTE_DESC_OFFSET (namesz, align)`, the header and name rounded up to `align`. -/
def noteDescOffset (align : NoteAlign) (namesz : Nat) : Nat :=
  Elf64_Nhdr.byteSize + namesz + alignPadding align (Elf64_Nhdr.byteSize + namesz)

/-- The next note's offset from the start of this one: binutils'
`ELF_NOTE_NEXT_OFFSET (namesz, descsz, align)`. -/
def noteNextOffset (align : NoteAlign) (namesz descsz : Nat) : Nat :=
  noteDescOffset align namesz + descsz +
    alignPadding align (noteDescOffset align namesz + descsz)

/-- Lengths and paddings agree with the header under the declared alignment. Padding is
measured from the start of the note, which the container places at an aligned offset; for
`.four` this is `WellFormed` (`NotePayload.wellFormedAt_four` in `Thms`). -/
def NotePayload.WellFormedAt (align : NoteAlign) (payload : NotePayload) : Prop :=
  payload.name.len = payload.header.n_namesz.toNat ∧
  payload.descriptor.len = payload.header.n_descsz.toNat ∧
  payload.namePadding.len = alignPadding align (Elf64_Nhdr.byteSize + payload.name.len) ∧
  payload.descriptorPadding.len =
    alignPadding align (noteDescOffset align payload.name.len + payload.descriptor.len)

instance (align : NoteAlign) (payload : NotePayload) : Decidable (payload.WellFormedAt align) := by
  unfold NotePayload.WellFormedAt
  infer_instance

/-- Decode one note under a declared alignment. The caller supplies a buffer bounded to the
note area and an `offset` at which the container's alignment holds. The returned offset is
buffer-relative. `decodeAligned .four` is `decodeAligned4` (`decodeAligned_four` in `Thms`). -/
def NotePayload.decodeAligned (align : NoteAlign) (bytes : Bytes) (offset : Nat := 0) :
    Option (NotePayload × Nat) := do
  let header ← Elf64_Nhdr.decode bytes offset
  let namesz := header.n_namesz.toNat
  let descsz := header.n_descsz.toNat
  let nameStart := offset + Elf64_Nhdr.byteSize
  let nameEnd := nameStart + namesz
  let descStart := offset + noteDescOffset align namesz
  let descEnd := descStart + descsz
  let next := offset + noteNextOffset align namesz descsz
  guard (next ≤ bytes.len)
  pure ({ header
          name := bytes.slice nameStart namesz
          namePadding := bytes.slice nameEnd (descStart - nameEnd)
          descriptor := bytes.slice descStart descsz
          descriptorPadding := bytes.slice descEnd (next - descEnd) }, next)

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

def Elf64_Dyn.tableEntry (bytes : Bytes) (base byteLength index : Nat) : Option Elf64_Dyn :=
  readTableEntry (fun b o => Elf64_Dyn.decode b o) Elf64_Dyn.byteSize bytes base byteLength index

end Silmaril.Elf.CAbi.Records
