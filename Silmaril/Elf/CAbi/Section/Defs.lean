module

public import Silmaril.Formats.ELF.Types

/-! # The ELF64 section-header C ABI

`Elf64_Shdr` follows the C declaration in the Linux `elf(5)` reference. Each
field is retained at its declared width through the bounded little-endian
reader, and section names and links remain indices. `SHT_NOBITS` has a
conceptual file offset and a nonzero size may describe memory without file
bytes. The strict table profile rejects an entry size other than 64 bytes.

Source: https://man7.org/linux/man-pages/man5/elf.5.html
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Section

abbrev Bytes := Silmaril.Formats.ELF.Bytes

structure Elf64_Shdr where
  sh_name : Nat
  sh_type : Nat
  sh_flags : Nat
  sh_addr : Nat
  sh_offset : Nat
  sh_size : Nat
  sh_link : Nat
  sh_info : Nat
  sh_addralign : Nat
  sh_entsize : Nat
  deriving DecidableEq, Repr

inductive Field where
  | sh_name | sh_type | sh_flags | sh_addr | sh_offset | sh_size
  | sh_link | sh_info | sh_addralign | sh_entsize
  deriving DecidableEq, Repr

def Field.slice : Field → Nat × Nat
  | .sh_name => (0, 4)
  | .sh_type => (4, 4)
  | .sh_flags => (8, 8)
  | .sh_addr => (16, 8)
  | .sh_offset => (24, 8)
  | .sh_size => (32, 8)
  | .sh_link => (40, 4)
  | .sh_info => (44, 4)
  | .sh_addralign => (48, 8)
  | .sh_entsize => (56, 8)

/-- Section types named by `elf(5)` and the gABI. -/
inductive SectionType where
  | null | progbits | symtab | strtab | rela | hash | dynamic | note | nobits | rel | shlib
  | dynsym | initArray | finiArray | preinitArray | group | symtabShndx
  | gnuAttributes | gnuHash | gnuLiblist | checksum | gnuVerdef | gnuVerneed | gnuVersym
  | unknown (raw : Nat)
  | osSpecific (raw : Nat)
  | processorSpecific (raw : Nat)
  | applicationSpecific (raw : Nat)
  deriving DecidableEq, Repr

def SHT_NULL : Nat := 0
def SHT_PROGBITS : Nat := 1
def SHT_SYMTAB : Nat := 2
def SHT_STRTAB : Nat := 3
def SHT_RELA : Nat := 4
def SHT_HASH : Nat := 5
def SHT_DYNAMIC : Nat := 6
def SHT_NOTE : Nat := 7
def SHT_NOBITS : Nat := 8
def SHT_REL : Nat := 9
def SHT_SHLIB : Nat := 10
def SHT_DYNSYM : Nat := 11
def SHT_INIT_ARRAY : Nat := 14
def SHT_FINI_ARRAY : Nat := 15
def SHT_PREINIT_ARRAY : Nat := 16
def SHT_GROUP : Nat := 17
def SHT_SYMTAB_SHNDX : Nat := 18
def SHT_GNU_ATTRIBUTES : Nat := 0x6ffffff5
def SHT_GNU_HASH : Nat := 0x6ffffff6
def SHT_GNU_LIBLIST : Nat := 0x6ffffff7
def SHT_CHECKSUM : Nat := 0x6ffffff8
def SHT_GNU_VERDEF : Nat := 0x6ffffffd
def SHT_GNU_VERNEED : Nat := 0x6ffffffe
def SHT_GNU_VERSYM : Nat := 0x6fffffff
def SHT_LOOS : Nat := 0x60000000
def SHT_HIOS : Nat := 0x6fffffff
def SHT_LOPROC : Nat := 0x70000000
def SHT_HIPROC : Nat := 0x7fffffff
def SHT_LOUSER : Nat := 0x80000000
def SHT_HIUSER : Nat := 0x8fffffff
def SHN_UNDEF : Nat := 0
def SHN_LORESERVE : Nat := 0xff00
def SHN_LOPROC : Nat := 0xff00
def SHN_HIPROC : Nat := 0xff1f
def SHN_ABS : Nat := 0xfff1
def SHN_COMMON : Nat := 0xfff2
def SHN_XINDEX : Nat := 0xffff
def SHN_HIRESERVE : Nat := 0xffff

def SectionType.raw : SectionType → Nat
  | .null => SHT_NULL
  | .progbits => SHT_PROGBITS
  | .symtab => SHT_SYMTAB
  | .strtab => SHT_STRTAB
  | .rela => SHT_RELA
  | .hash => SHT_HASH
  | .dynamic => SHT_DYNAMIC
  | .note => SHT_NOTE
  | .nobits => SHT_NOBITS
  | .rel => SHT_REL
  | .shlib => SHT_SHLIB
  | .dynsym => SHT_DYNSYM
  | .initArray => SHT_INIT_ARRAY
  | .finiArray => SHT_FINI_ARRAY
  | .preinitArray => SHT_PREINIT_ARRAY
  | .group => SHT_GROUP
  | .symtabShndx => SHT_SYMTAB_SHNDX
  | .gnuAttributes => SHT_GNU_ATTRIBUTES
  | .gnuHash => SHT_GNU_HASH
  | .gnuLiblist => SHT_GNU_LIBLIST
  | .checksum => SHT_CHECKSUM
  | .gnuVerdef => SHT_GNU_VERDEF
  | .gnuVerneed => SHT_GNU_VERNEED
  | .gnuVersym => SHT_GNU_VERSYM
  | .unknown raw | .osSpecific raw | .processorSpecific raw | .applicationSpecific raw => raw

def SectionType.decode (raw : Nat) : SectionType :=
  if raw = SHT_NULL then .null else if raw = SHT_PROGBITS then .progbits else if raw = SHT_SYMTAB then .symtab
  else if raw = SHT_STRTAB then .strtab else if raw = SHT_RELA then .rela else if raw = SHT_HASH then .hash
  else if raw = SHT_DYNAMIC then .dynamic else if raw = SHT_NOTE then .note else if raw = SHT_NOBITS then .nobits
  else if raw = SHT_REL then .rel else if raw = SHT_SHLIB then .shlib else if raw = SHT_DYNSYM then .dynsym
  else if raw = SHT_INIT_ARRAY then .initArray else if raw = SHT_FINI_ARRAY then .finiArray
  else if raw = SHT_PREINIT_ARRAY then .preinitArray else if raw = SHT_GROUP then .group
  else if raw = SHT_SYMTAB_SHNDX then .symtabShndx else if raw = SHT_GNU_ATTRIBUTES then .gnuAttributes
  else if raw = SHT_GNU_HASH then .gnuHash else if raw = SHT_GNU_LIBLIST then .gnuLiblist
  else if raw = SHT_CHECKSUM then .checksum else if raw = SHT_GNU_VERDEF then .gnuVerdef
  else if raw = SHT_GNU_VERNEED then .gnuVerneed else if raw = SHT_GNU_VERSYM then .gnuVersym
  else if SHT_LOOS ≤ raw ∧ raw ≤ SHT_HIOS then .osSpecific raw
  else if SHT_LOPROC ≤ raw ∧ raw ≤ SHT_HIPROC then .processorSpecific raw
  else if SHT_LOUSER ≤ raw ∧ raw ≤ SHT_HIUSER then .applicationSpecific raw
  else .unknown raw

/-- `sh_flags` bits. `raw` includes every unknown or architecture-specific bit. -/
structure Flags where
  raw : Nat
  deriving DecidableEq, Repr

def SHF_WRITE : Nat := 1
def SHF_ALLOC : Nat := 2
def SHF_EXECINSTR : Nat := 4
def SHF_MASKPROC : Nat := 0xf0000000

def bitGet (raw mask : Nat) : Bool := (raw / mask) % 2 == 1

def bitSet (raw mask : Nat) (enabled : Bool) : Nat :=
  if enabled then if bitGet raw mask then raw else raw + mask
  else if bitGet raw mask then raw - mask else raw

def Flags.writable (flags : Flags) : Bool := bitGet flags.raw SHF_WRITE
def Flags.alloc (flags : Flags) : Bool := bitGet flags.raw SHF_ALLOC
def Flags.executable (flags : Flags) : Bool := bitGet flags.raw SHF_EXECINSTR
def Flags.processorBits (flags : Flags) : Nat := flags.raw &&& SHF_MASKPROC
def Flags.setWritable (flags : Flags) (enabled : Bool) : Flags := { raw := bitSet flags.raw SHF_WRITE enabled }
def Flags.setAlloc (flags : Flags) (enabled : Bool) : Flags := { raw := bitSet flags.raw SHF_ALLOC enabled }
def Flags.setExecutable (flags : Flags) (enabled : Bool) : Flags := { raw := bitSet flags.raw SHF_EXECINSTR enabled }

def readLEList (bytes : List (BitVec 8)) (offset : Nat) : Nat → Option Nat
  | 0 => some 0
  | width + 1 => do
    let byte ← bytes[offset]?
    let rest ← readLEList bytes (offset + 1) width
    pure (byte.toNat + 256 * rest)

def readLE (bytes : Bytes) (offset : Nat) (width : Nat) : Option Nat :=
  readLEList bytes.toList offset width

def readRawList (bytes : List (BitVec 8)) (offset : Nat) : Option Elf64_Shdr := do
  let sh_name ← readLEList bytes (offset + 0) 4
  let sh_type ← readLEList bytes (offset + 4) 4
  let sh_flags ← readLEList bytes (offset + 8) 8
  let sh_addr ← readLEList bytes (offset + 16) 8
  let sh_offset ← readLEList bytes (offset + 24) 8
  let sh_size ← readLEList bytes (offset + 32) 8
  let sh_link ← readLEList bytes (offset + 40) 4
  let sh_info ← readLEList bytes (offset + 44) 4
  let sh_addralign ← readLEList bytes (offset + 48) 8
  let sh_entsize ← readLEList bytes (offset + 56) 8
  pure ⟨sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize⟩

def readRaw (bytes : Bytes) (offset : Nat) : Option Elf64_Shdr :=
  readRawList bytes.toList offset

def fixedSize : Nat := 64

def tableFits (fileSize offset entrySize count : Nat) : Prop :=
  entrySize = fixedSize ∧ offset ≤ fileSize ∧ count ≤ (fileSize - offset) / entrySize

instance (fileSize offset entrySize count : Nat) : Decidable (tableFits fileSize offset entrySize count) := by
  unfold tableFits
  infer_instance

def rawTableFits (fileSize offset entrySize count : Nat) : Prop :=
  fixedSize ≤ entrySize ∧ offset ≤ fileSize ∧ count ≤ (fileSize - offset) / entrySize

instance (fileSize offset entrySize count : Nat) : Decidable (rawTableFits fileSize offset entrySize count) := by
  unfold rawTableFits
  infer_instance

def rawEntryOffset (fileSize offset entrySize count index : Nat) : Option Nat := do
  guard (index < count)
  guard (fixedSize ≤ entrySize)
  guard (offset ≤ fileSize)
  guard (count ≤ (fileSize - offset) / entrySize)
  pure (offset + entrySize * index)

def entryOffset (fileSize offset entrySize count index : Nat) : Option Nat := do
  guard (index < count)
  guard (entrySize = fixedSize)
  guard (offset ≤ fileSize)
  guard (count ≤ (fileSize - offset) / entrySize)
  pure (offset + entrySize * index)

def readTable (bytes : Bytes) (fileSize offset entrySize count : Nat) : Option (List Elf64_Shdr) := do
  guard (tableFits fileSize offset entrySize count)
  (List.range count).mapM (fun index => do
    let position ← entryOffset fileSize offset entrySize count index
    readRaw bytes position)

/-- A raw table reads the fixed record prefix from an entry whose declared size is at least the
fixed ELF64 size. Extra bytes remain available to a caller that models an extended ABI. -/
def readRawTable (bytes : Bytes) (offset entrySize count : Nat) : Option (List Elf64_Shdr) := do
  guard (rawTableFits bytes.size offset entrySize count)
  (List.range count).mapM (fun index => do
    let position ← rawEntryOffset bytes.size offset entrySize count index
    readRaw bytes position)

/-- The strict profile rejects a larger `e_shentsize` instead of silently truncating it. -/
def readStrictTable (bytes : Bytes) (fileSize offset entrySize count : Nat) : Option (List Elf64_Shdr) :=
  readTable bytes fileSize offset entrySize count

end Silmaril.Elf.CAbi.Section
