module

public import Silmaril.Elf.Sqlelf.Tables
public import Silmaril.Elf.Sqlelf.Headers.Defs
public import Silmaril.Elf.CAbi.Records.Loader.Defs

/-! # SQLELF `elf_dynamic_entries` from the ELF parse

SQLELF at the pinned revision (`docs/projects/sqlelf.md`) emits one `elf_dynamic_entries` row per
entry of LIEF 0.17.6's `binary.dynamic_entries`: `path`, `tag` and `value`, from
`entry.tag.name` and `entry.value`. This module computes those rows from `Silmaril.Elf.parse` for
an explicit path. It is a projection of the verified AST and raw `PT_DYNAMIC` bytes, not a general
model of LIEF, so it returns rows only when upstream behaviour on the file is pinned down:

* `invalid`: the parse rejects the bytes. Upstream silently yields no rows when LIEF cannot load a
  file; here parse rejection is kept distinct from both `unsupported` and valid zero rows;
* `unsupported`: the parse accepts the file, but its `elf_dynamic_entries` table is outside the
  modeled profile. This covers:
  * program-header tables outside `Parse.PhdrsProfile` or exceeding LIEF's `NB_MAX_SEGMENTS`
    (`10000`);
  * a `PT_DYNAMIC` segment outside `Headers.dynamicTableMatchesLief` (not wrapped by a bounded
    `PT_LOAD` segment at matching file offset, not `DT_NULL`-terminated strictly inside
    `PT_DYNAMIC`'s `p_filesz`, or having `1000` or more non-null entries);
  * tags without a modeled machine-independent LIEF 0.17.6 `DynamicEntry.TAG` name: unassigned
    or unknown tags (such as `31` or `0x12345`, where upstream raises `AttributeError`),
    `0xffffffffffffffff` (`UNKNOWN`), processor-range tags (`0x70000000..0x7fffffff`, which LIEF
    names per architecture), and OS-specific tags (`0x60000000..0x6fffffff`) on `EM_IA_64` (`50`,
    where LIEF shifts them by `IA_64_DISC`);
* `rows`: a `DynamicEntriesTable String` containing the projected `DynamicEntryRow`s in table
  order, preserving duplicate tags and including the terminating `DT_NULL` row (with its raw
  `d_un` value, matching LIEF 0.17.6's `Parser::parse_dynamic_entries`). A file in profile with no
  `PT_DYNAMIC` segment — even if it has a `SHT_DYNAMIC` section — yields valid zero rows
  (`.rows ⟨[]⟩`), distinct from `unsupported` and `invalid`.

The `value` column is always the raw 64-bit unsigned `d_un` word (equivalently `d_val` or
`d_ptr.fileAddr` in `Silmaril.Elf.CAbi.Records.Elf64_Dyn`), without string-table resolution even
for `DT_NEEDED`, `DT_SONAME`, `DT_RPATH` or `DT_RUNPATH`. SQLite's signed 64-bit integer limit
(`< 2 ^ 63`) is a downstream SQL encoding constraint documented in `docs/projects/sqlelf.md` and
is not applied here (actual D2 SQL encoding is out of scope).

Sources: <https://github.com/fzakaria/sqlelf/blob/b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd/sqlelf/elf.py>,
<https://github.com/lief-project/LIEF/blob/0.17.6/include/LIEF/ELF/DynamicEntry.hpp>,
<https://github.com/lief-project/LIEF/blob/0.17.6/src/ELF/DynamicEntry.cpp>,
<https://github.com/lief-project/LIEF/blob/0.17.6/src/ELF/Parser.tcc>.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.DynamicEntries

open Silmaril.Elf.CAbi.Records (DynTag Elf64_Dyn)
open Silmaril.X86.Link (Blob)

/-- ELF `EM_IA_64` (`50`). LIEF 0.17.6 shifts OS-specific dynamic tags (`0x60000000..0x6fffffff`)
by `IA_64_DISC` when `e_machine = EM_IA_64`. -/
def EM_IA_64 : Nat := 50

/-- A `Blob` viewed as `Silmaril.Elf.CAbi.Records.Bytes` (`Silmaril.KBytes`) for the checked
`Elf64_Dyn` array/record bridge. -/
def toKBytes (F : Blob) : Silmaril.Elf.CAbi.Records.Bytes := .leaf F.len F.n

/-- LIEF 0.17.6 `DynamicEntry.TAG` member name for every generic gABI `DynTag`.
Note that `DT_DEBUG` (`21`) is spelled `"DEBUG_TAG"` in LIEF 0.17.6. -/
def dynTagName : DynTag → String
  | .null => "NULL"
  | .needed => "NEEDED"
  | .pltrelsz => "PLTRELSZ"
  | .pltgot => "PLTGOT"
  | .hash => "HASH"
  | .strtab => "STRTAB"
  | .symtab => "SYMTAB"
  | .rela => "RELA"
  | .relasz => "RELASZ"
  | .relaent => "RELAENT"
  | .strsz => "STRSZ"
  | .syment => "SYMENT"
  | .init => "INIT"
  | .fini => "FINI"
  | .soname => "SONAME"
  | .rpath => "RPATH"
  | .symbolic => "SYMBOLIC"
  | .rel => "REL"
  | .relsz => "RELSZ"
  | .relent => "RELENT"
  | .pltrel => "PLTREL"
  | .debug => "DEBUG_TAG"
  | .textrel => "TEXTREL"
  | .jmprel => "JMPREL"
  | .bindNow => "BIND_NOW"
  | .initArray => "INIT_ARRAY"
  | .finiArray => "FINI_ARRAY"
  | .initArraysz => "INIT_ARRAYSZ"
  | .finiArraysz => "FINI_ARRAYSZ"
  | .runpath => "RUNPATH"
  | .flags => "FLAGS"
  | .preinitArray => "PREINIT_ARRAY"
  | .preinitArraysz => "PREINIT_ARRAYSZ"
  | .symtabShndx => "SYMTAB_SHNDX"
  | .relrsz => "RELRSZ"
  | .relr => "RELR"
  | .relrent => "RELRENT"

/-- LIEF 0.17.6 `DynamicEntry.TAG` member names in the OS-specific range
(`0x60000000..0x6fffffff`) for non-IA-64 architectures. -/
def osTagName? (raw : Nat) : Option String :=
  if raw = 0x6000000d then some "ANDROID_REL_OFFSET"
  else if raw = 0x6000000e then some "ANDROID_REL_SIZE"
  else if raw = 0x6000000f then some "ANDROID_REL"
  else if raw = 0x60000010 then some "ANDROID_RELSZ"
  else if raw = 0x60000011 then some "ANDROID_RELA"
  else if raw = 0x60000012 then some "ANDROID_RELASZ"
  else if raw = 0x6fffe000 then some "ANDROID_RELR"
  else if raw = 0x6fffe001 then some "ANDROID_RELRSZ"
  else if raw = 0x6fffe003 then some "ANDROID_RELRENT"
  else if raw = 0x6fffe005 then some "ANDROID_RELRCOUNT"
  else if raw = 0x6ffffef5 then some "GNU_HASH"
  else if raw = 0x6ffffef6 then some "TLSDESC_PLT"
  else if raw = 0x6ffffef7 then some "TLSDESC_GOT"
  else if raw = 0x6ffffff0 then some "VERSYM"
  else if raw = 0x6ffffff9 then some "RELACOUNT"
  else if raw = 0x6ffffffa then some "RELCOUNT"
  else if raw = 0x6ffffffb then some "FLAGS_1"
  else if raw = 0x6ffffffc then some "VERDEF"
  else if raw = 0x6ffffffd then some "VERDEFNUM"
  else if raw = 0x6ffffffe then some "VERNEED"
  else if raw = 0x6fffffff then some "VERNEEDNUM"
  else none

/-- LIEF 0.17.6 `DynamicEntry.TAG` member name for a raw 64-bit unsigned `d_tag` pattern, given
`e_machine`. Generic gABI tags are classified through `Silmaril.Elf.CAbi.Records.DynTag.ofRaw`.
Unassigned, unknown, processor-specific (`0x70000000..0x7fffffff`), `0xffffffffffffffff`, and
IA-64 OS-specific tags return `none` (`unsupported`). -/
def tagName? (machine raw : Nat) : Option String :=
  if raw < 2 ^ 64 then
    match DynTag.ofRaw (Int64.ofUInt64 (UInt64.ofNat raw)) with
    | some tag => some (dynTagName tag)
    | none => if machine ≠ EM_IA_64 then osTagName? raw else none
  else none

/-- The projected `elf_dynamic_entries` row of one dynamic entry, when its tag is in the modeled
profile. `value` is the raw 64-bit `d_un` word. -/
def row? (path : String) (machine : Nat) (d : Dyn) : Option DynamicEntryRow := do
  let tag ← tagName? machine d.tag
  pure ⟨path, tag, d.val⟩

/-- What the projection says about a file. -/
inductive Outcome where
  /-- The parse rejects the bytes. -/
  | invalid
  /-- The file parses, but its `elf_dynamic_entries` table is outside the modeled profile. -/
  | unsupported
  /-- The `elf_dynamic_entries` table for the file. -/
  | rows (table : DynamicEntriesTable String)

/-- The rows, if any. -/
def Outcome.rows? : Outcome → Option (Rows String .dynamicEntries)
  | .rows t => some t.rows
  | _ => none

/-- `elf_dynamic_entries` of a parsed file with path `path` and bytes `bytes`.
When `PT_DYNAMIC` is present and matches LIEF's bounded `PT_LOAD`-wrapped source
(`Headers.dynamicTableMatchesLief`), the emitted rows are the non-null entries of `A.dynamic` in
order followed by the terminating `DT_NULL` entry with its raw `d_un` word read from `bytes`. -/
def ofFile (path : String) (bytes : Silmaril.Formats.ELF.Bytes) (A : File) : Outcome :=
  if Parse.PhdrsProfile A.header ∧ A.header.programCount ≤ Headers.maxSegments then
    match A.phdrs.find? (·.kind == PT_DYNAMIC) with
    | none => .rows ⟨[]⟩
    | some ptDyn =>
      if Headers.dynamicTableMatchesLief bytes A ptDyn then
        match A.dynamic.mapM (row? path A.header.machine),
              Silmaril.Formats.ELF.readLE bytes (ptDyn.offset + 16 * A.dynamic.length + 8) 8 with
        | some rs, some nullVal => .rows ⟨rs ++ [⟨path, "NULL", nullVal⟩]⟩
        | _, _ => .unsupported
      else .unsupported
  else .unsupported

/-- `elf_dynamic_entries` of the file `F` at path `path`. -/
def ofBlob (path : String) (F : Blob) : Outcome :=
  match parse F with
  | none => .invalid
  | some A => ofFile path F.bytes A

end Silmaril.Elf.Sqlelf.DynamicEntries
