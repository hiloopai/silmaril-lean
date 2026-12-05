module

import Silmaril.Elf.CAbi.Records.Thms

@[expose] public section
namespace Silmaril.Elf.CAbi.Records

private def sym : Elf64_Sym :=
  { st_name := 7, st_info := 0xA2, st_other := 0x81, st_shndx := 3,
    st_value := 0x401000, st_size := 42 }

private def rel : Elf64_Rel := { r_offset := 0x20, r_info := joinRInfo 12 7 }

private def rela : Elf64_Rela :=
  { r_offset := 0x20, r_info := joinRInfo 12 7, r_addend := Int64.ofInt (-4) }

private def nhdr : Elf64_Nhdr := { n_namesz := 4, n_descsz := 8, n_type := 0xABCD }

example : Elf64_Sym.decode (Elf64_Sym.encode sym) = some sym := by decide +kernel
example : Elf64_Rel.decode (Elf64_Rel.encode rel) = some rel := by decide +kernel
example : Elf64_Rela.decode (Elf64_Rela.encode rela) = some rela := by decide +kernel
example : Elf64_Nhdr.decode (Elf64_Nhdr.encode nhdr) = some nhdr := by decide +kernel

example : Elf64_Sym.decode (Elf64_Sym.encode sym ++ .leaf 1 0xFF) = some sym := by decide +kernel
example : Elf64_Rela.decode (.leaf 23 0) = none := by decide +kernel

example : Elf64_Sym.decode (.leaf 3 0) = none := by decide +kernel

private def note : NotePayload :=
  { header := { n_namesz := 4, n_descsz := 3, n_type := 1 }
    name := .leaf 4 0x554E4700
    namePadding := .leaf 0 0
    descriptor := .leaf 3 0x030201
    descriptorPadding := .leaf 1 0xFF }

example : note.WellFormed := by decide +kernel
example : note.paddedSize = 20 := by decide +kernel


example : stInfoBinding sym.st_info = 10 ∧ stInfoType sym.st_info = 2 := by decide +kernel
example : stOtherVisibility sym.st_other = 1 := by decide +kernel
example : rInfoSymbol rel.r_info = 12 ∧ rInfoType rel.r_info = 7 := by decide +kernel

end Silmaril.Elf.CAbi.Records
