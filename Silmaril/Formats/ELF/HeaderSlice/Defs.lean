module

public import Silmaril.Formats.ELF.Types

/-! # ELF64 little-endian headers from byte slices

The reader consumes fixed-position fields from the ELF header as specified by the
[System V gABI](https://refspecs.linuxfoundation.org/elf/gabi4+/ch4.eheader.html).
The accepted profile uses ordinary table numbering and checks the spans of present tables.
The header record omits `EI_PAD`. The table entries and executable semantics are outside
the scope of this profile.
-/

@[expose] public section

namespace Silmaril.Formats.ELF.HeaderSlice

/-- Offset and length in bytes to an optional unsigned little-endian value. -/
abbrev SliceReader := Nat → Nat → Option Nat

/-- Reference little-endian interpretation. The first byte supplies the least significant
eight bits. Every requested byte must exist. A zero-length read returns zero. -/
def readLE (byteAt : Nat → Option (BitVec 8)) (offset : Nat) : Nat → Option Nat
  | 0 => some 0
  | width + 1 => do
    let byte ← byteAt offset
    let rest ← readLE byteAt (offset + 1) width
    pure (byte.toNat + 256 * rest)

/-- The fixed-position observations that determine the decoded header. -/
inductive Field where
  | magic | elfClass | dataEncoding | identVersion | osABI | abiVersion
  | fileType | machine | version | entry | programOffset | sectionOffset | flags
  | headerSize | programEntrySize | programCount | sectionEntrySize | sectionCount
  | sectionNameIndex

/-- The absolute byte offset and width of this field. -/
def Field.slice : Field → Nat × Nat
  | .magic => (0, 4)
  | .elfClass => (4, 1)
  | .dataEncoding => (5, 1)
  | .identVersion => (6, 1)
  | .osABI => (7, 1)
  | .abiVersion => (8, 1)
  | .fileType => (16, 2)
  | .machine => (18, 2)
  | .version => (20, 4)
  | .entry => (24, 8)
  | .programOffset => (32, 8)
  | .sectionOffset => (40, 8)
  | .flags => (48, 4)
  | .headerSize => (52, 2)
  | .programEntrySize => (54, 2)
  | .programCount => (56, 2)
  | .sectionEntrySize => (58, 2)
  | .sectionCount => (60, 2)
  | .sectionNameIndex => (62, 2)

def Field.read (field : Field) (reader : SliceReader) : Option Nat :=
  let (offset, width) := field.slice
  reader offset width

/-- Agreement on the exact slices used by the header decoder. -/
def Agree (left right : SliceReader) : Prop :=
  ∀ field : Field, field.read left = field.read right

/-- Decode the fixed fields after checking the ELF magic, class, byte order and identification
version. The reader supplies the unsigned value of each requested little-endian slice. -/
def decodeFields (reader : SliceReader) : Option Header := do
  let read := fun field : Field => field.read reader
  guard ((← read .magic) = 0x464c457f)
  guard ((← read .elfClass) = 2)
  guard ((← read .dataEncoding) = 1)
  guard ((← read .identVersion) = 1)
  let osABI ← read .osABI
  let abiVersion ← read .abiVersion
  let fileType ← read .fileType
  let machine ← read .machine
  let version ← read .version
  let entry ← read .entry
  let programOffset ← read .programOffset
  let sectionOffset ← read .sectionOffset
  let flags ← read .flags
  let headerSize ← read .headerSize
  let programEntrySize ← read .programEntrySize
  let programCount ← read .programCount
  let sectionEntrySize ← read .sectionEntrySize
  let sectionCount ← read .sectionCount
  let sectionNameIndex ← read .sectionNameIndex
  pure ⟨osABI, abiVersion, fileType, machine, version, entry, programOffset, sectionOffset,
    flags, headerSize, programEntrySize, programCount, sectionEntrySize, sectionCount,
    sectionNameIndex⟩

/-- A present table starts after the header, uses the expected record size and fits in the file.
The end offset is computed in unbounded `Nat` arithmetic. -/
def TableFits (fileSize offset entrySize count expectedSize : Nat) : Prop :=
  64 ≤ offset ∧ entrySize = expectedSize ∧ offset + entrySize * count ≤ fileSize

instance (fileSize offset entrySize count expectedSize : Nat) :
    Decidable (TableFits fileSize offset entrySize count expectedSize) := by
  unfold TableFits
  infer_instance

/-- The fixed-header profile. Zero counts denote absent tables with zero offsets. An absent
section table has no name index. An index of zero also means no name table in a present table.
The entry sizes of absent tables are ignored. -/
def Valid (fileSize : Nat) (header : Header) : Prop :=
  64 ≤ fileSize ∧ header.headerSize = 64 ∧ header.version = 1 ∧
  header.programCount < 0xffff ∧ header.sectionCount < 0xff00 ∧
  (if header.programCount = 0 then header.programOffset = 0 else
    TableFits fileSize header.programOffset header.programEntrySize header.programCount 56) ∧
  (if header.sectionCount = 0 then header.sectionOffset = 0 ∧ header.sectionNameIndex = 0 else
    TableFits fileSize header.sectionOffset header.sectionEntrySize header.sectionCount 64 ∧
    header.sectionNameIndex < header.sectionCount)

instance (fileSize : Nat) (header : Header) : Decidable (Valid fileSize header) := by
  unfold Valid
  infer_instance

/-- Decode and check the fixed-header profile for a supplied file size. -/
def decode (reader : SliceReader) (fileSize : Nat) : Option Header :=
  (decodeFields reader).filter (fun header => decide (Valid fileSize header))

/-- A candidate checker, suitable for closed kernel reductions with a concrete slice reader. -/
def check (reader : SliceReader) (fileSize : Nat) (candidate : Header) : Bool :=
  decide (decode reader fileSize = some candidate)

/-- A header fact about the reference little-endian byte observations and supplied file size.
The caller supplies the byte function and the size of the file it represents. -/
def HeaderIs (byteAt : Nat → Option (BitVec 8)) (fileSize : Nat) (header : Header) : Prop :=
  decode (readLE byteAt) fileSize = some header

instance (byteAt : Nat → Option (BitVec 8)) (fileSize : Nat) (header : Header) :
    Decidable (HeaderIs byteAt fileSize header) := by
  unfold HeaderIs
  infer_instance

end Silmaril.Formats.ELF.HeaderSlice
