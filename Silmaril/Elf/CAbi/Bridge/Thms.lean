module

public import Silmaril.Elf.CAbi.Bridge.Defs
public import Silmaril.Elf.Parse.Thms
public import Mathlib.Logic.Equiv.Defs
import Silmaril.Proofs.Elf.CAbi.Bridge.Basic
import Silmaril.Proofs.Elf.CAbi.Bridge.Parse

/-! # The C ABI table records against the certified readers and the parse

PROVED (standard axioms), for program headers and section headers alike:

* **Records.** `phdrEquiv`, `shdrEquiv`: the C records and the certified records are the same
  data under other field names. `readLE_eq`: the C ABI byte reader is the certified one.
  `readRaw_eq`: one C record is the certified record at the same offset, every field included.
* **Tables.** `readStrictTable_eq`: the strict C table reads `count` records at stride 56 (64)
  exactly when the entry size is 56 (64) and `offset + 56 * count ≤ fileSize`. With
  `fileSize = bytes.size` it is the certified `readTable` (`readStrictTable_readTable`).
  `readRawTable_eq_strict`: at the ordinary entry size the raw prefix reader is the strict one.
* **Headers.** `readProgramHeaders_eq`, `readSectionHeaders_eq`: for a nonempty table, the
  certified header-driven reader is the strict C table at the header's offset, entry size and
  count, under the header conditions of the certified reader that the C table cannot see
  (no `PN_XNUM` or `SHN_LORESERVE` count, a table after the 64-byte ELF header, and
  `e_shstrndx` inside the section table).
* **The parse.** `parses_phdrs`, `parses_shdrs`: when `Silmaril.Elf.Parses F A` holds, under
  `Parse.PhdrsProfile` (`Parse.ShdrsProfile`) and a nonzero count, the strict C table of `F`
  is the AST's program headers (the headers of the AST's sections), renamed.
* **Type codes.** `ProgramType.raw_decode`, `SectionType.raw_decode`: classification keeps the raw
  value, so an unknown, OS-specific, processor-specific or application code is not lost.

NOT CLAIMED. The strict C profile is not the certified profile in general:

* `readStrictTable_empty`: an empty C table still requires the ordinary entry size and
  `offset ≤ fileSize`. The certified readers and the parse accept an empty table with any entry
  size, including the `e_phentsize = 0` of a typical relocatable object
  (`Tests.emptyPhdrsWithZeroEntrySize`);
* `readRawTable` accepts `e_phentsize > 56` (`e_shentsize > 64`) and drops each entry's tail.
  The certified readers and the parse reject that table (`Tests.wideEntries`);
* `readStrictTable` checks the span against the `fileSize` argument. That argument agrees
  with the certified reader only when it is the byte count.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Bridge

open Silmaril.Formats.ELF (ProgramHeader SectionHeader Header readProgramHeader
  readSectionHeader readProgramHeaders readSectionHeaders)
open Silmaril.Elf (Parses File)
open Silmaril.X86.Link (Blob)

namespace Program
open Silmaril.Elf.CAbi.Program

/-- The C program header and the certified program header carry the same data. -/
def phdrEquiv : Elf64_Phdr ≃ ProgramHeader where
  toFun := toProgramHeader
  invFun := ofProgramHeader
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The C ABI little-endian reader is the certified reader. -/
theorem readLE_eq (bytes : Bytes) (offset width : Nat) :
    readLE bytes offset width = Silmaril.Formats.ELF.readLE bytes offset width :=
  Proofs.Elf.CAbi.Bridge.Program.readLE_eq bytes offset width

/-- One C record is the certified record at the same offset. -/
theorem readRaw_eq (bytes : Bytes) (offset : Nat) :
    readRaw bytes offset = (readProgramHeader bytes offset).map ofProgramHeader :=
  Proofs.Elf.CAbi.Bridge.Program.readRaw_eq bytes offset

/-- The strict table: entry size 56 and a span check, then records at stride 56. -/
theorem readStrictTable_eq (bytes : Bytes) (fileSize offset entrySize count : Nat) :
    readStrictTable bytes fileSize offset entrySize count =
      if entrySize = 56 ∧ offset + 56 * count ≤ fileSize then
        ((List.range count).mapM fun i => readProgramHeader bytes (offset + 56 * i)).map
          (List.map ofProgramHeader)
      else none :=
  Proofs.Elf.CAbi.Bridge.Program.readStrictTable_eq bytes fileSize offset entrySize count

/-- Over the byte count, the strict table is the certified `readTable`. -/
theorem readStrictTable_readTable (bytes : Bytes) (offset count : Nat) :
    readStrictTable bytes bytes.size offset 56 count =
      (Silmaril.Formats.ELF.readTable readProgramHeader bytes offset 56 count).map
        (List.map ofProgramHeader) :=
  Proofs.Elf.CAbi.Bridge.Program.readStrictTable_readTable bytes offset count

/-- An empty strict table still checks the entry size and the offset. -/
theorem readStrictTable_empty (bytes : Bytes) (fileSize offset entrySize : Nat) :
    readStrictTable bytes fileSize offset entrySize 0 =
      if entrySize = 56 ∧ offset ≤ fileSize then some [] else none := by
  rw [readStrictTable_eq]; simp [Option.pure_def]

/-- A nonempty certified program-header table is the strict C table under the header
conditions the C table does not check. -/
theorem readProgramHeaders_eq (bytes : Bytes) (h : Header) (hk : h.programCount ≠ 0) :
    readProgramHeaders bytes h =
      if h.programCount < 0xffff ∧ 64 ≤ h.programOffset then
        (readStrictTable bytes bytes.size h.programOffset h.programEntrySize h.programCount).map
          (List.map toProgramHeader)
      else none :=
  Proofs.Elf.CAbi.Bridge.Program.readProgramHeaders_eq bytes h hk

/-- At entry size 56 the raw prefix table is the strict table. -/
theorem readRawTable_eq_strict (bytes : Bytes) (offset count : Nat) :
    readRawTable bytes offset 56 count = readStrictTable bytes bytes.size offset 56 count :=
  Proofs.Elf.CAbi.Bridge.Program.readRawTable_eq_strict bytes offset count

/-- Classification keeps the raw program type. -/
theorem ProgramType.raw_decode (raw : Nat) : (ProgramType.decode raw).raw = raw :=
  Proofs.Elf.CAbi.Bridge.Program.ProgramType.raw_decode raw

/-- The program headers of a parse are the strict C table of its file. -/
theorem parses_phdrs {F : Blob} {A : File} (hA : Parses F A)
    (hp : Silmaril.Elf.Parse.PhdrsProfile A.header) (hk : A.header.programCount ≠ 0) :
    readStrictTable F.bytes F.bytes.size A.header.programOffset A.header.programEntrySize
      A.header.programCount = some (A.phdrs.map ofProgramHeader) :=
  Proofs.Elf.CAbi.Bridge.parses_phdrs hA hp hk

end Program

namespace Section
open Silmaril.Elf.CAbi.Section

/-- The C section header and the certified section header carry the same data. -/
def shdrEquiv : Elf64_Shdr ≃ SectionHeader where
  toFun := toSectionHeader
  invFun := ofSectionHeader
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The C ABI little-endian reader is the certified reader. -/
theorem readLE_eq (bytes : Bytes) (offset width : Nat) :
    readLE bytes offset width = Silmaril.Formats.ELF.readLE bytes offset width :=
  Proofs.Elf.CAbi.Bridge.Section.readLE_eq bytes offset width

/-- One C record is the certified record at the same offset. -/
theorem readRaw_eq (bytes : Bytes) (offset : Nat) :
    readRaw bytes offset = (readSectionHeader bytes offset).map ofSectionHeader :=
  Proofs.Elf.CAbi.Bridge.Section.readRaw_eq bytes offset

/-- The strict table: entry size 64 and a span check, then records at stride 64. -/
theorem readStrictTable_eq (bytes : Bytes) (fileSize offset entrySize count : Nat) :
    readStrictTable bytes fileSize offset entrySize count =
      if entrySize = 64 ∧ offset + 64 * count ≤ fileSize then
        ((List.range count).mapM fun i => readSectionHeader bytes (offset + 64 * i)).map
          (List.map ofSectionHeader)
      else none :=
  Proofs.Elf.CAbi.Bridge.Section.readStrictTable_eq bytes fileSize offset entrySize count

/-- Over the byte count, the strict table is the certified `readTable`. -/
theorem readStrictTable_readTable (bytes : Bytes) (offset count : Nat) :
    readStrictTable bytes bytes.size offset 64 count =
      (Silmaril.Formats.ELF.readTable readSectionHeader bytes offset 64 count).map
        (List.map ofSectionHeader) :=
  Proofs.Elf.CAbi.Bridge.Section.readStrictTable_readTable bytes offset count

/-- An empty strict table still checks the entry size and the offset. -/
theorem readStrictTable_empty (bytes : Bytes) (fileSize offset entrySize : Nat) :
    readStrictTable bytes fileSize offset entrySize 0 =
      if entrySize = 64 ∧ offset ≤ fileSize then some [] else none := by
  rw [readStrictTable_eq]; simp [Option.pure_def]

/-- A nonempty certified section-header table is the strict C table under the header
conditions the C table does not check. -/
theorem readSectionHeaders_eq (bytes : Bytes) (h : Header) (hk : h.sectionCount ≠ 0) :
    readSectionHeaders bytes h =
      if h.sectionCount < 0xff00 ∧ h.sectionNameIndex < h.sectionCount ∧
          64 ≤ h.sectionOffset then
        (readStrictTable bytes bytes.size h.sectionOffset h.sectionEntrySize h.sectionCount).map
          (List.map toSectionHeader)
      else none :=
  Proofs.Elf.CAbi.Bridge.Section.readSectionHeaders_eq bytes h hk

/-- At entry size 64 the raw prefix table is the strict table. -/
theorem readRawTable_eq_strict (bytes : Bytes) (offset count : Nat) :
    readRawTable bytes offset 64 count = readStrictTable bytes bytes.size offset 64 count :=
  Proofs.Elf.CAbi.Bridge.Section.readRawTable_eq_strict bytes offset count

/-- Classification keeps the raw section type. -/
theorem SectionType.raw_decode (raw : Nat) : (SectionType.decode raw).raw = raw :=
  Proofs.Elf.CAbi.Bridge.Section.SectionType.raw_decode raw

/-- The section headers of a parse are the strict C table of its file. -/
theorem parses_shdrs {F : Blob} {A : File} (hA : Parses F A)
    (hp : Silmaril.Elf.Parse.ShdrsProfile A.header) (hk : A.header.sectionCount ≠ 0) :
    readStrictTable F.bytes F.bytes.size A.header.sectionOffset A.header.sectionEntrySize
      A.header.sectionCount = some (A.sections.map fun s => ofSectionHeader s.header) :=
  Proofs.Elf.CAbi.Bridge.parses_shdrs hA hp hk

end Section

end Silmaril.Elf.CAbi.Bridge
