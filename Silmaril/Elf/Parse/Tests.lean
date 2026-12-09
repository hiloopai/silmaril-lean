module

public import Silmaril.Elf.Parse.Thms

/-! # The parse problem: regression examples at the byte boundary

Small files, closed by kernel reduction, that pin the documented behaviour of `Silmaril.Elf.parse`
and its difference from the certified record readers (`Parse.PhdrsProfile`,
`Parse.ShdrsProfile`):

* a 64-byte header-only `ET_EXEC` parses, with no program headers or sections, and the
  certified readers agree;
* one byte short, neither the parse's header nor `readHeader` accepts it;
* `e_phnum = 1` with `e_phoff = 0`: `phdrs` reads the table over the ELF header, outside
  `PhdrsProfile`, and the certified reader rejects it;
* extended section numbering (`e_shnum = 0`, `e_shoff ≠ 0`): the parse has no sections, outside
  `ShdrsProfile`, and the certified reader rejects it;
* a wrong `e_phentsize` fails both.
-/

namespace Silmaril.Elf.Parse.Tests

open Silmaril.Elf.Link.DynElf (Rd blobRead leVal)
open Silmaril.X86.Link (Blob)
open Silmaril.Formats.ELF (readHeader readProgramHeaders readSectionHeaders)

/-- The 64 bytes of an ELF64 little-endian x86-64 `ET_EXEC` header with no tables. -/
def headerOnly : List Nat :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,  -- e_ident
   2, 0, 0x3e, 0, 1, 0, 0, 0,                                    -- e_type, e_machine, e_version
   0, 0, 0, 0, 0, 0, 0, 0,                                       -- e_entry
   0, 0, 0, 0, 0, 0, 0, 0,                                       -- e_phoff
   0, 0, 0, 0, 0, 0, 0, 0,                                       -- e_shoff
   0, 0, 0, 0, 64, 0, 56, 0, 0, 0, 64, 0, 0, 0, 0, 0]            -- e_flags … e_shstrndx

/-- The blob of a byte list. -/
def blob (bs : List Nat) : Blob := ⟨leVal bs, bs.length⟩

/-- `headerOnly` with byte `i` set to `v`. -/
def patch (i v : Nat) : Blob := blob (headerOnly.set i v)

example : headerOnly.length = 64 := by decide

/-! ## A header-only file -/

example : (parse (blob headerOnly)).isSome = true := by decide +kernel
example :
    ((parse (blob headerOnly)).map fun A => (A.phdrs, A.sections.length)) = some ([], 0) := by
  decide +kernel
example : (readHeader (blob headerOnly).bytes).isSome = true := by decide +kernel
example : (header.run (blobRead (blob headerOnly))).isSome = true := by decide +kernel

/-! ## One byte short -/

example : header.run (blobRead (blob (headerOnly.take 63))) = none := by decide +kernel
example : readHeader (blob (headerOnly.take 63)).bytes = none := by decide +kernel

/-! ## Program headers over the ELF header: accepted by `phdrs` only -/

/-- `e_phnum = 1`, `e_phoff = 0`. -/
def phdrsOverHeader : Blob := patch 56 1

example : ((header.run (blobRead phdrsOverHeader)).bind fun h =>
    (phdrs h).run (blobRead phdrsOverHeader)).isSome = true := by decide +kernel
example : ((header.run (blobRead phdrsOverHeader)).map fun h => decide (PhdrsProfile h)) =
    some false := by
  decide +kernel
example : ((readHeader phdrsOverHeader.bytes).bind fun h =>
    readProgramHeaders phdrsOverHeader.bytes h) = none := by decide +kernel

/-! ## Extended section numbering: no sections in the parse, rejected by the certified reader -/

/-- `e_shnum = 0`, `e_shoff = 64`. -/
def extendedNumbering : Blob := patch 40 64

example : ((parse extendedNumbering).map (·.sections.length)) = some 0 := by decide +kernel
example : ((readHeader extendedNumbering.bytes).bind fun h =>
    readSectionHeaders extendedNumbering.bytes h) = none := by decide +kernel

/-! ## A wrong entry size fails both -/

/-- `e_phnum = 1`, `e_phoff = 64`, `e_phentsize = 32`. -/
def badEntrySize : Blob :=
  blob ((((headerOnly.set 56 1).set 32 64).set 54 32) ++ List.replicate 56 0)

example : parse badEntrySize = none := by decide +kernel
example : ((readHeader badEntrySize.bytes).bind fun h =>
    readProgramHeaders badEntrySize.bytes h) = none := by decide +kernel

end Silmaril.Elf.Parse.Tests
