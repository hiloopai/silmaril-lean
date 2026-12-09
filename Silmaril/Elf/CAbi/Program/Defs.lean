module

public import Silmaril.Formats.ELF.Types

/-! # The ELF64 program-header C ABI

`Elf64_Phdr` follows the Linux `elf(5)` declaration exactly. ELF64 places
`p_flags` immediately after `p_type`, unlike ELF32. All decoded values remain
raw natural numbers, so an architecture-specific or future value is preserved.
The raw reader decodes one fixed 56-byte record. The strict table profile
requires the ordinary 56-byte entry size and checks the complete table span.

Source: https://man7.org/linux/man-pages/man5/elf.5.html
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Program

abbrev Bytes := Silmaril.Formats.ELF.Bytes

structure Elf64_Phdr where
  p_type : Nat
  p_flags : Nat
  p_offset : Nat
  p_vaddr : Nat
  p_paddr : Nat
  p_filesz : Nat
  p_memsz : Nat
  p_align : Nat
  deriving DecidableEq, Repr

/-- The byte positions and widths of the ELF64 program header fields. -/
inductive Field where
  | p_type | p_flags | p_offset | p_vaddr | p_paddr | p_filesz | p_memsz | p_align
  deriving DecidableEq, Repr

def Field.slice : Field → Nat × Nat
  | .p_type => (0, 4)
  | .p_flags => (4, 4)
  | .p_offset => (8, 8)
  | .p_vaddr => (16, 8)
  | .p_paddr => (24, 8)
  | .p_filesz => (32, 8)
  | .p_memsz => (40, 8)
  | .p_align => (48, 8)

/-- Program-header type values named by `elf(5)`. -/
inductive ProgramType where
  | null | load | dynamic | interp | note | shlib | phdr | tls
  | gnuStack
  | unknown (raw : Nat)
  | processorSpecific (raw : Nat)
  deriving DecidableEq, Repr

def PT_NULL : Nat := 0
def PT_LOAD : Nat := 1
def PT_DYNAMIC : Nat := 2
def PT_INTERP : Nat := 3
def PT_NOTE : Nat := 4
def PT_SHLIB : Nat := 5
def PT_PHDR : Nat := 6
def PT_TLS : Nat := 7
def PT_LOPROC : Nat := 0x70000000
def PT_HIPROC : Nat := 0x7fffffff
def PT_GNU_STACK : Nat := 0x6474e551

def ProgramType.raw : ProgramType → Nat
  | .null => PT_NULL
  | .load => PT_LOAD
  | .dynamic => PT_DYNAMIC
  | .interp => PT_INTERP
  | .note => PT_NOTE
  | .shlib => PT_SHLIB
  | .phdr => PT_PHDR
  | .tls => PT_TLS
  | .gnuStack => PT_GNU_STACK
  | .unknown raw | .processorSpecific raw => raw

def ProgramType.decode (raw : Nat) : ProgramType :=
  if raw = PT_NULL then .null else if raw = PT_LOAD then .load else if raw = PT_DYNAMIC then .dynamic
  else if raw = PT_INTERP then .interp else if raw = PT_NOTE then .note else if raw = PT_SHLIB then .shlib
  else if raw = PT_PHDR then .phdr else if raw = PT_TLS then .tls else if raw = PT_GNU_STACK then .gnuStack
  else if PT_LOPROC ≤ raw ∧ raw ≤ PT_HIPROC then .processorSpecific raw
  else .unknown raw

/-- `p_flags` bits. Unknown bits remain in `raw`. -/
structure Flags where
  raw : Nat
  deriving DecidableEq, Repr

def PF_X : Nat := 1
def PF_W : Nat := 2
def PF_R : Nat := 4

def bitGet (raw mask : Nat) : Bool := (raw / mask) % 2 == 1

def bitSet (raw mask : Nat) (enabled : Bool) : Nat :=
  if enabled then if bitGet raw mask then raw else raw + mask
  else if bitGet raw mask then raw - mask else raw

def Flags.executable (flags : Flags) : Bool := bitGet flags.raw PF_X
def Flags.writable (flags : Flags) : Bool := bitGet flags.raw PF_W
def Flags.readable (flags : Flags) : Bool := bitGet flags.raw PF_R
def Flags.setExecutable (flags : Flags) (enabled : Bool) : Flags := { raw := bitSet flags.raw PF_X enabled }
def Flags.setWritable (flags : Flags) (enabled : Bool) : Flags := { raw := bitSet flags.raw PF_W enabled }
def Flags.setReadable (flags : Flags) (enabled : Bool) : Flags := { raw := bitSet flags.raw PF_R enabled }

def readLEList (bytes : List (BitVec 8)) (offset : Nat) : Nat → Option Nat
  | 0 => some 0
  | width + 1 => do
    let byte ← bytes[offset]?
    let rest ← readLEList bytes (offset + 1) width
    pure (byte.toNat + 256 * rest)

def readLE (bytes : Bytes) (offset : Nat) (width : Nat) : Option Nat :=
  readLEList bytes.toList offset width

def readRawList (bytes : List (BitVec 8)) (offset : Nat) : Option Elf64_Phdr := do
  let p_type ← readLEList bytes (offset + 0) 4
  let p_flags ← readLEList bytes (offset + 4) 4
  let p_offset ← readLEList bytes (offset + 8) 8
  let p_vaddr ← readLEList bytes (offset + 16) 8
  let p_paddr ← readLEList bytes (offset + 24) 8
  let p_filesz ← readLEList bytes (offset + 32) 8
  let p_memsz ← readLEList bytes (offset + 40) 8
  let p_align ← readLEList bytes (offset + 48) 8
  pure ⟨p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align⟩

def readRaw (bytes : Bytes) (offset : Nat) : Option Elf64_Phdr :=
  readRawList bytes.toList offset

def fixedSize : Nat := 56

def tableFits (fileSize offset entrySize count : Nat) : Prop :=
  entrySize = fixedSize ∧ offset ≤ fileSize ∧ count ≤ (fileSize - offset) / entrySize

instance (fileSize offset entrySize count : Nat) : Decidable (tableFits fileSize offset entrySize count) := by
  unfold tableFits
  infer_instance

/-- A checked entry offset. The bound is established before indexing the bytes. -/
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

def readTable (bytes : Bytes) (fileSize offset entrySize count : Nat) : Option (List Elf64_Phdr) := do
  guard (tableFits fileSize offset entrySize count)
  (List.range count).mapM (fun index => do
    let position ← entryOffset fileSize offset entrySize count index
    readRaw bytes position)

/-- A raw table reads the fixed record prefix from an entry whose declared size is at least the
fixed ELF64 size. Extra bytes remain available to a caller that models an extended ABI. -/
def readRawTable (bytes : Bytes) (offset entrySize count : Nat) : Option (List Elf64_Phdr) := do
  guard (rawTableFits bytes.size offset entrySize count)
  (List.range count).mapM (fun index => do
    let position ← rawEntryOffset bytes.size offset entrySize count index
    readRaw bytes position)

/-- Strict ELF64 table parsing rejects larger `e_phentsize` values explicitly.
The raw prefix reader remains available for callers handling an extended ABI. -/
def readStrictTable (bytes : Bytes) (fileSize offset entrySize count : Nat) : Option (List Elf64_Phdr) :=
  readTable bytes fileSize offset entrySize count

end Silmaril.Elf.CAbi.Program
