module

public import Silmaril.Elf.CAbi.Records.Defs

/-!
# ELF64 dynamic entries: union readings, tags and arrays

`Elf64_Dyn` (in `Silmaril.Elf.CAbi.Records.Defs`) keeps the signed tag and the 8 bytes of
the `d_un` union as raw values. This module adds three layers over it.

* **Union readings.** `d_val` reads the storage as an `Elf64_Xword`; `d_ptr` reads it as an
  `Elf64_Addr`, wrapped in `DynPtr` so that an unrelocated file address is not silently used
  as an integer. Neither reading changes the stored bits.
* **Which reading applies.** `gabiUnionUse` is the gABI rule: Table 8.1 for the tags it
  lists, and for other tags from `DT_ENCODING` up the even/odd encoding rule, except between
  `DT_HIOS` and `DT_LOPROC`. `gnuUnionUse` refines that exempt gap with glibc's value range, address range
  and versioning tags. Older processor supplements predate the encoding rule, so a parity
  answer in the processor range is the gABI's rule and not a psABI fact.
* **Known tags.** `DynTag` enumerates the generic gABI tags. `Elf64_Dyn.classify` sends an
  entry to `.known tag d_un` or keeps it as `.other raw`; both directions are lossless
  (`DynEntry.toRaw_classify`, `Elf64_Dyn.classify_toRaw` in `Thms`).

`readArray` reads a `_DYNAMIC` array up to `DT_NULL` the way the loader model
`Silmaril.Elf.Link.DynElf.Elf.dynFrom` does: at most `count` entries, and the terminating
entry's `d_un` is not read.

Sources: the gABI 4.3 draft, “Dynamic Section”
(https://gabi.xinuos.com/elf/08-dynamic.html), elf(5) “Dynamic tags (Dyn)”, and glibc 2.40
`elf/elf.h` for the GNU ranges.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Records

open Constants.Dynamic

/-- An `Elf64_Addr` read from `d_un.d_ptr`: a virtual address as stored in the file. elf(5):
the run-time address is computed from this value and the object's memory base. -/
structure DynPtr where
  fileAddr : UInt64
  deriving DecidableEq, Repr

/-- The run-time address for a load bias `base` (`0` for `ET_EXEC`), wrapping modulo 2^64. -/
def DynPtr.atBase (ptr : DynPtr) (base : UInt64) : UInt64 := base + ptr.fileAddr

namespace Elf64_Dyn

/-- `d_un.d_val`: the union storage read as an integer. -/
def d_val (entry : Elf64_Dyn) : UInt64 := entry.d_un

/-- `d_un.d_ptr`: the union storage read as an unrelocated file address. -/
def d_ptr (entry : Elf64_Dyn) : DynPtr := ⟨entry.d_un⟩

/-- An entry whose union holds a value. -/
def ofVal (tag : Int64) (value : UInt64) : Elf64_Dyn := ⟨tag, value⟩

/-- An entry whose union holds a file address. -/
def ofPtr (tag : Int64) (ptr : DynPtr) : Elf64_Dyn := ⟨tag, ptr.fileAddr⟩

end Elf64_Dyn

/-- How a tag uses `d_un`. `valOrIgnored` is the encoding rule's answer for odd tags: the
gABI only says such an entry uses `d_val` or neither member. -/
inductive DynUnionUse where
  | val
  | ptr
  | ignored
  | valOrIgnored
  | unspecified
  deriving DecidableEq, Repr

/-- gABI 4.3 draft Table 8.1, for the tags it lists. Tags 31 and 38 are unassigned. -/
def gabiTableUse : Nat → DynUnionUse
  | 0 => .ignored
  | 1 | 2 => .val
  | 3 | 4 | 5 | 6 | 7 => .ptr
  | 8 | 9 | 10 | 11 => .val
  | 12 | 13 => .ptr
  | 14 | 15 => .val
  | 16 => .ignored
  | 17 => .ptr
  | 18 | 19 | 20 => .val
  | 21 => .ptr
  | 22 => .ignored
  | 23 => .ptr
  | 24 => .ignored
  | 25 | 26 => .ptr
  | 27 | 28 | 29 | 30 => .val
  | 32 => .ptr
  | 33 => .val
  | 34 => .ptr
  | 35 => .val
  | 36 => .ptr
  | 37 | 39 => .val
  | _ => .unspecified

/-- The gABI reading of `d_un` for a raw tag: Table 8.1 where it lists the tag, otherwise the
encoding rule for tags from `DT_ENCODING` up, outside `DT_HIOS`..`DT_LOPROC`. Negative tags
and the remaining unlisted tags have no generic reading. -/
def gabiUnionUse (tag : Int64) : DynUnionUse :=
  if tag < 0 then .unspecified
  else match gabiTableUse tag.toInt.toNat with
    | .unspecified =>
      if tag < DT_ENCODING ∨ (DT_HIOS < tag ∧ tag < DT_LOPROC) then .unspecified
      else if tag.toInt % 2 = 0 then .ptr
      else .valOrIgnored
    | use => use

/-- `gabiUnionUse`, with glibc's assignments between `DT_HIOS` and `DT_LOPROC`: the value
range `DT_VALRNGLO..DT_VALRNGHI`, the address range `DT_ADDRRNGLO..DT_ADDRRNGHI`, and the
versioning and count tags. Other tags in that gap stay `unspecified`. -/
def gnuUnionUse (tag : Int64) : DynUnionUse :=
  if DT_HIOS < tag ∧ tag < DT_LOPROC then
    if Gnu.DT_VALRNGLO ≤ tag ∧ tag ≤ Gnu.DT_VALRNGHI then .val
    else if Gnu.DT_ADDRRNGLO ≤ tag ∧ tag ≤ Gnu.DT_ADDRRNGHI then .ptr
    else if tag = Gnu.DT_VERSYM ∨ tag = Gnu.DT_VERDEF ∨ tag = Gnu.DT_VERNEED then .ptr
    else if tag = Gnu.DT_RELACOUNT ∨ tag = Gnu.DT_RELCOUNT ∨ tag = Gnu.DT_FLAGS_1 ∨
        tag = Gnu.DT_VERDEFNUM ∨ tag = Gnu.DT_VERNEEDNUM then .val
    else .unspecified
  else gabiUnionUse tag

/-- The generic tags of gABI Table 8.1 with fixed values. `DT_ENCODING` is a range marker
that shares its value with `DT_PREINIT_ARRAY`; `DT_SYMTABSZ` is draft-only and the range
markers are not tags, so none of them is a constructor. -/
inductive DynTag where
  | null | needed | pltrelsz | pltgot | hash | strtab | symtab | rela | relasz | relaent
  | strsz | syment | init | fini | soname | rpath | symbolic | rel | relsz | relent | pltrel
  | debug | textrel | jmprel | bindNow | initArray | finiArray | initArraysz | finiArraysz
  | runpath | flags | preinitArray | preinitArraysz | symtabShndx | relrsz | relr | relrent
  deriving DecidableEq, Repr

namespace DynTag

def raw : DynTag → Int64
  | .null => DT_NULL
  | .needed => DT_NEEDED
  | .pltrelsz => DT_PLTRELSZ
  | .pltgot => DT_PLTGOT
  | .hash => DT_HASH
  | .strtab => DT_STRTAB
  | .symtab => DT_SYMTAB
  | .rela => DT_RELA
  | .relasz => DT_RELASZ
  | .relaent => DT_RELAENT
  | .strsz => DT_STRSZ
  | .syment => DT_SYMENT
  | .init => DT_INIT
  | .fini => DT_FINI
  | .soname => DT_SONAME
  | .rpath => DT_RPATH
  | .symbolic => DT_SYMBOLIC
  | .rel => DT_REL
  | .relsz => DT_RELSZ
  | .relent => DT_RELENT
  | .pltrel => DT_PLTREL
  | .debug => DT_DEBUG
  | .textrel => DT_TEXTREL
  | .jmprel => DT_JMPREL
  | .bindNow => DT_BIND_NOW
  | .initArray => DT_INIT_ARRAY
  | .finiArray => DT_FINI_ARRAY
  | .initArraysz => DT_INIT_ARRAYSZ
  | .finiArraysz => DT_FINI_ARRAYSZ
  | .runpath => DT_RUNPATH
  | .flags => DT_FLAGS
  | .preinitArray => DT_PREINIT_ARRAY
  | .preinitArraysz => DT_PREINIT_ARRAYSZ
  | .symtabShndx => DT_SYMTAB_SHNDX
  | .relrsz => DT_RELRSZ
  | .relr => DT_RELR
  | .relrent => DT_RELRENT

def all : List DynTag :=
  [.null, .needed, .pltrelsz, .pltgot, .hash, .strtab, .symtab, .rela, .relasz, .relaent,
   .strsz, .syment, .init, .fini, .soname, .rpath, .symbolic, .rel, .relsz, .relent, .pltrel,
   .debug, .textrel, .jmprel, .bindNow, .initArray, .finiArray, .initArraysz, .finiArraysz,
   .runpath, .flags, .preinitArray, .preinitArraysz, .symtabShndx, .relrsz, .relr, .relrent]

/-- The known tag with this raw value, if any. -/
def ofRaw (tag : Int64) : Option DynTag := all.find? (·.raw == tag)

/-- The tag's `d_un` reading from gABI Table 8.1. -/
def unionUse (tag : DynTag) : DynUnionUse := gabiUnionUse tag.raw

end DynTag

/-- A dynamic entry with a known generic tag, or a raw entry kept as read. The union storage is
kept in both cases, including for tags whose union the gABI calls ignored. -/
inductive DynEntry where
  | known (tag : DynTag) (d_un : UInt64)
  | other (raw : Elf64_Dyn)
  deriving DecidableEq, Repr

def DynEntry.toRaw : DynEntry → Elf64_Dyn
  | .known tag d_un => ⟨tag.raw, d_un⟩
  | .other raw => raw

/-- A typed reading of the union under the gABI rule. -/
inductive DynValue where
  | val (value : UInt64)
  | ptr (ptr : DynPtr)
  | none
  deriving DecidableEq, Repr

namespace Elf64_Dyn

/-- Classify by tag. Unknown tags, including OS and processor tags, stay raw. -/
def classify (entry : Elf64_Dyn) : DynEntry :=
  match DynTag.ofRaw entry.d_tag with
  | some tag => .known tag entry.d_un
  | none => .other entry

/-- The union read as the gABI rule says, for known generic tags only. Tags with ignored
unions read as `.none`. Unknown tags give `Option.none`, not a guess. -/
def gabiValue (entry : Elf64_Dyn) : Option DynValue :=
  match entry.classify with
  | .other _ => Option.none
  | .known tag _ =>
    match tag.unionUse with
    | .val => some (.val entry.d_val)
    | .ptr => some (.ptr entry.d_ptr)
    | _ => some .none

/-- Read a `_DYNAMIC` array at `offset`: at most `count` entries, stopping before the first
`DT_NULL`, whose `d_un` is not read. Any out-of-range read fails the whole array. -/
def readArray (bytes : Bytes) (offset : Nat) : Nat → Option (List Elf64_Dyn)
  | 0 => some []
  | count + 1 => do
    let d_tag ← Wire.readI64 bytes offset
    if d_tag = DT_NULL then pure [] else do
      let d_un ← Wire.readU64 bytes (offset + 8)
      let rest ← readArray bytes (offset + 16) count
      pure (⟨d_tag, d_un⟩ :: rest)

/-- The `(tag, value)` pair of the loader model: both raw words as natural numbers, the tag as
its unsigned 64-bit pattern. -/
def toPair (entry : Elf64_Dyn) : Nat × Nat := (entry.d_tag.toUInt64.toNat, entry.d_un.toNat)

end Elf64_Dyn

end Silmaril.Elf.CAbi.Records
