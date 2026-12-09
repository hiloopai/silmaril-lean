module

import Silmaril.Elf.CAbi.Records.Thms
import Silmaril.Elf.CAbi.Records.Dynamic.Thms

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

/-! ## Dynamic entries -/

open Constants.Dynamic in
private def needed : Elf64_Dyn := Elf64_Dyn.ofVal DT_NEEDED 0x1a
open Constants.Dynamic in
private def strtab : Elf64_Dyn := Elf64_Dyn.ofPtr DT_STRTAB ⟨0x4003c8⟩

example : Elf64_Dyn.decode (Elf64_Dyn.encode needed) = some needed := by decide +kernel
-- A negative tag keeps its sign through the wire's two's-complement bits.
example : Elf64_Dyn.decode (.leaf 16 (0xFFFFFFFFFFFFFFFE + 7 * 2 ^ 64)) =
    some ⟨Int64.ofInt (-2), 7⟩ := by decide +kernel
-- Bytes are little-endian: tag 1, then `d_un` 0x1a.
example : Elf64_Dyn.decode (.leaf 16 (1 + 0x1a * 2 ^ 64)) = some needed := by decide +kernel
example : Elf64_Dyn.decode (.leaf 15 0) = none := by decide +kernel
example : Elf64_Dyn.decode (.leaf 1 0 ++ Elf64_Dyn.encode strtab) 1 = some strtab := by
  decide +kernel

private def dynBytes : Bytes :=
  Elf64_Dyn.encode needed ++ Elf64_Dyn.encode strtab ++ Elf64_Dyn.encode ⟨0, 0xdead⟩ ++
    Elf64_Dyn.encode needed

-- `readArray` stops before `DT_NULL`, even with entries after it.
example : Elf64_Dyn.readArray dynBytes 0 4 = some [needed, strtab] := by decide +kernel
-- The entry bound is respected without a terminator.
example : Elf64_Dyn.readArray dynBytes 0 1 = some [needed] := by decide +kernel
-- A truncated array fails as a whole.
example : Elf64_Dyn.readArray (Elf64_Dyn.encode needed ++ .leaf 4 0) 0 2 = none := by
  decide +kernel
example : Elf64_Dyn.tableEntry dynBytes 0 64 3 = some needed := by decide +kernel
example : Elf64_Dyn.tableEntry dynBytes 0 64 4 = none := by decide +kernel
example : Elf64_Dyn.tableEntry dynBytes 0 60 0 = none := by decide +kernel

example : needed.classify = .known .needed 0x1a := by decide +kernel
example : strtab.gabiValue = some (.ptr ⟨0x4003c8⟩) := by decide +kernel
example : needed.gabiValue = some (.val 0x1a) := by decide +kernel
example : (⟨0, 0xdead⟩ : Elf64_Dyn).gabiValue = some .none := by decide +kernel

open Constants.Dynamic in
-- GNU tags stay raw; glibc's ranges give their union reading.
example : (⟨Gnu.DT_GNU_HASH, 0x400308⟩ : Elf64_Dyn).classify = .other ⟨Gnu.DT_GNU_HASH, 0x400308⟩ ∧
    gabiUnionUse Gnu.DT_GNU_HASH = .unspecified ∧ gnuUnionUse Gnu.DT_GNU_HASH = .ptr ∧
    gnuUnionUse Gnu.DT_FLAGS_1 = .val ∧ gnuUnionUse Gnu.DT_VERSYM = .ptr ∧
    gnuUnionUse Gnu.DT_CHECKSUM = .val := by decide +kernel

open Constants.Dynamic in
example : gabiUnionUse DT_PREINIT_ARRAY = .ptr ∧ gabiUnionUse DT_RELRENT = .val ∧ gabiUnionUse 41 = .valOrIgnored ∧
    gabiUnionUse 40 = .ptr ∧ gabiUnionUse 38 = .ptr ∧
    gabiUnionUse DT_SYMBOLIC = .ignored ∧ gabiUnionUse (Int64.ofInt (-1)) = .unspecified ∧
    gabiUnionUse 31 = .unspecified ∧ gabiUnionUse DT_LOOS = .valOrIgnored ∧
    gabiUnionUse X86_64.DT_X86_64_PLT = .ptr ∧
    gabiUnionUse X86_64.DT_X86_64_PLTSZ = .valOrIgnored := by decide +kernel

-- The 37 generic tags have distinct values, and each reads as Table 8.1 says.
example : DynTag.all.length = 37 ∧ (DynTag.all.map (·.raw)).Nodup := by decide +kernel
example : DynTag.all.map DynTag.unionUse =
    [.ignored, .val, .val, .ptr, .ptr, .ptr, .ptr, .ptr, .val, .val, .val, .val, .ptr, .ptr,
     .val, .val, .ignored, .ptr, .val, .val, .val, .ptr, .ignored, .ptr, .ignored, .ptr, .ptr,
     .val, .val, .val, .val, .ptr, .val, .ptr, .val, .ptr, .val] := by
  decide +kernel

/-! ## Note alignment profiles -/

-- `.note.gnu.property` on x86-64: 8-byte aligned, `GNU\0`, one 4-byte property padded to 8.
private def gnuProperty : NotePayload :=
  { header := { n_namesz := 4, n_descsz := 16, n_type := Constants.GnuNote.NT_GNU_PROPERTY_TYPE_0 }
    name := .leaf 4 0x00554E47
    namePadding := .leaf 0 0
    descriptor := .leaf 16 (0xc0000002 + 4 * 2 ^ 32 + 3 * 2 ^ 64)
    descriptorPadding := .leaf 0 0 }

example : gnuProperty.WellFormedAt .eight := by decide +kernel
example : gnuProperty.paddedSize = 32 := by decide +kernel
example : (NotePayload.decodeAligned .eight gnuProperty.encode).map (·.2) = some 32 := by
  decide +kernel

-- With a six-byte name the profiles differ: the descriptor starts at 20 or at 24.
example : noteDescOffset .four 6 = 20 ∧ noteDescOffset .eight 6 = 24 := by decide +kernel
example : noteNextOffset .four 6 3 = 24 ∧ noteNextOffset .eight 6 3 = 32 := by decide +kernel
-- The 8-byte name padding is measured from the note start, not from the name length alone.
example : noteDescOffset .eight 4 = 16 := by decide +kernel
example : note.WellFormedAt .four ∧ ¬ note.WellFormedAt .eight := by decide +kernel
example : NoteAlign.ofDeclared 0 = some .four ∧ NoteAlign.ofDeclared 8 = some .eight ∧
    NoteAlign.ofDeclared 16 = none := by decide +kernel

end Silmaril.Elf.CAbi.Records
