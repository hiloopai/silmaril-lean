module

public import Silmaril.Elf.Sqlelf.Tables
public import Silmaril.Elf.Parse.Defs
public import Silmaril.Elf.CAbi.Header.Defs
public import Silmaril.Formats.ELF.Reader

/-! # SQLELF `elf_headers` from the ELF parse

SQLELF at the pinned revision (`docs/projects/sqlelf.md`) emits one `elf_headers` row per loaded
binary: `path`, `type`, `machine`, `version`, `entry` and `is_pie`, from
`binary.header.file_type.name`, `binary.header.machine_type.name`,
`binary.header.identity_version.name` (`e_ident[EI_VERSION]`, not `e_version`),
`binary.header.entrypoint` (`e_entry`) and `binary.is_pie`. This module computes that row from
`Silmaril.Elf.parse` for an explicit path. It is a projection of the verified AST, not a general
model of LIEF, so it returns a row only when upstream behaviour on the file is pinned down:

* `invalid`: the parse rejects the bytes. Upstream silently yields no rows when LIEF cannot load a
  file; here parse rejection is kept distinct;
* `unsupported`: the parse accepts the file, but the emitted row is outside the modeled profile.
  This covers file types outside `ET_NONE..ET_CORE` and unmodeled/unknown `e_machine` values
  (upstream raises `AttributeError` when LIEF has no enum member), as well as `ET_DYN` files whose
  program-header or `PT_DYNAMIC` layout is outside LIEF's modeled `is_pie` conditions (headers
  outside `Parse.PhdrsProfile`, `e_phnum > 10000`, or an `ET_DYN` without `PT_INTERP` whose
  `PT_DYNAMIC` segment is not wrapped at matching file offset by a bounded `PT_LOAD` segment or is
  not `DT_NULL`-terminated within `PT_DYNAMIC` and 1000 entries);
* `rows`: a singleton `HeadersTable String` containing the projected `HeaderRow`.

Unlike `Silmaril.Elf.CAbi.Header.parseStrict`, this projection does not require the narrow
Linux/GNU ABI profile (`ei_osabi = 3`, `ei_abiversion = 0`, `e_version = 1`): both `Silmaril.Elf.parse`
and LIEF 0.17.6 accept `ELFOSABI_SYSV` (`0`) as well as `ELFOSABI_LINUX` (`3`) and arbitrary
`e_version`.

Sources: <https://github.com/fzakaria/sqlelf/blob/b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd/sqlelf/elf.py>,
<https://github.com/lief-project/LIEF/blob/0.17.6/include/LIEF/ELF/Header.hpp>,
<https://github.com/lief-project/LIEF/blob/0.17.6/src/ELF/Header.cpp>,
<https://github.com/lief-project/LIEF/blob/0.17.6/src/ELF/Binary.cpp>,
<https://github.com/lief-project/LIEF/blob/0.17.6/src/ELF/Parser.tcc>.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.Headers

open Silmaril.Formats.ELF (ProgramHeader)
open Silmaril.Elf.CAbi.Header
open Silmaril.X86.Link (Blob)

/-- ELF `DT_FLAGS_1` dynamic tag (`0x6ffffffb`). -/
def DT_FLAGS_1 : Nat := 0x6ffffffb

/-- ELF `DF_1_PIE` flag bit in `DT_FLAGS_1` (`0x08000000`). -/
def DF_1_PIE : Nat := 0x08000000

/-- LIEF 0.17.6 `Parser::NB_MAX_SEGMENTS`. -/
def maxSegments : Nat := 10000

/-- LIEF 0.17.6 `Parser::NB_MAX_DYNAMIC_ENTRIES`. -/
def maxDynamicEntries : Nat := 1000

/-- LIEF 0.17.6 `Parser::MAX_SEGMENT_SIZE` (3 GiB). -/
def maxSegmentSize : Nat := 3 * 1024 * 1024 * 1024

/-- File bytes as a `ByteArray`, matching `Silmaril.Elf.CAbi.Header`. -/
def toByteArray (bytes : Silmaril.Formats.ELF.Bytes) : ByteArray :=
  ⟨bytes.map fun b => b.toNat.toUInt8⟩

/-- LIEF 0.17.6 `Header.FILE_TYPE` member name of `e_type`.
`none` outside `ET_NONE..ET_CORE`, where upstream raises `AttributeError`. -/
def fileTypeName? (raw : Nat) : Option String :=
  if raw = CAbi.Header.ET_NONE.toNat then some "NONE"
  else if raw = CAbi.Header.ET_REL.toNat then some "REL"
  else if raw = CAbi.Header.ET_EXEC.toNat then some "EXEC"
  else if raw = CAbi.Header.ET_DYN.toNat then some "DYN"
  else if raw = CAbi.Header.ET_CORE.toNat then some "CORE"
  else none

/-- LIEF 0.17.6 `ARCH` member name of `e_machine` for modeled architectures.
`none` for unmodeled or unknown `e_machine` values (unknown values raise `AttributeError`
upstream). -/
def machineName? (raw : Nat) : Option String :=
  if raw = EM_NONE.toNat then some "NONE"
  else if raw = EM_386.toNat then some "I386"
  else if raw = 8 then some "MIPS"
  else if raw = 20 then some "PPC"
  else if raw = 21 then some "PPC64"
  else if raw = 22 then some "S390"
  else if raw = EM_ARM.toNat then some "ARM"
  else if raw = EM_X86_64.toNat then some "X86_64"
  else if raw = EM_AARCH64.toNat then some "AARCH64"
  else if raw = 243 then some "RISCV"
  else if raw = 258 then some "LOONGARCH"
  else none

/-- LIEF 0.17.6 `Header.VERSION` member name of `e_ident[EI_VERSION]`. -/
def versionName? (raw : Nat) : Option String :=
  if raw = EV_NONE.toNat then some "NONE"
  else if raw = EV_CURRENT.toNat then some "CURRENT"
  else none

/-- Whether a `PT_LOAD` segment wraps `ptDyn` by virtual address, matching LIEF 0.17.6
`Parser::parse_dyn_table`. -/
def wrapsDynamic (ptDyn seg : ProgramHeader) : Bool :=
  seg.kind == PT_LOAD &&
  seg.virtualAddress ≤ ptDyn.virtualAddress &&
  ptDyn.virtualAddress < seg.virtualAddress + seg.memorySize &&
  seg.virtualAddress < ptDyn.virtualAddress + ptDyn.memorySize &&
  ptDyn.virtualAddress + ptDyn.memorySize ≤ seg.virtualAddress + seg.memorySize

/-- Conditions under which LIEF 0.17.6 `Parser::parse_dyn_table` reads the same dynamic entries as
`Silmaril.Elf.Parse.dynamic`: `ptDyn` is wrapped by a `PT_LOAD` segment whose last match maps
`ptDyn` to `ptDyn.offset` within the file and `MAX_SEGMENT_SIZE`, and `A.dynamic` terminates with
`DT_NULL` inside `ptDyn.fileSize` and `NB_MAX_DYNAMIC_ENTRIES`. -/
def dynamicTableMatchesLief (bytes : Silmaril.Formats.ELF.Bytes) (A : File)
    (ptDyn : ProgramHeader) : Bool :=
  match (A.phdrs.filter (wrapsDynamic ptDyn)).getLast? with
  | none => false
  | some loadSeg =>
    let relOff := ptDyn.virtualAddress - loadSeg.virtualAddress
    0 < loadSeg.fileSize &&
    loadSeg.fileSize < maxSegmentSize &&
    loadSeg.offset + loadSeg.fileSize ≤ bytes.size &&
    ptDyn.offset == loadSeg.offset + relOff &&
    relOff + ptDyn.fileSize ≤ loadSeg.fileSize &&
    A.dynamic.length < ptDyn.fileSize / 16 &&
    A.dynamic.length < maxDynamicEntries

/-- LIEF 0.17.6 `Binary::is_pie()` on a parsed file, when the file is in the modeled profile:
* non-`ET_DYN` files are never PIE (`false`);
* `ET_DYN` files within `Parse.PhdrsProfile` and `maxSegments` are PIE if they have a `PT_INTERP`
  segment (`true`), not PIE if they have neither `PT_INTERP` nor `PT_DYNAMIC` (`false`), and
  otherwise check `DF_1_PIE` on the first `DT_FLAGS_1` dynamic entry when `dynamicTableMatchesLief`
  holds. -/
def isPie? (bytes : Silmaril.Formats.ELF.Bytes) (A : File) : Option Bool :=
  if A.header.fileType ≠ CAbi.Header.ET_DYN.toNat then
    some false
  else if Parse.PhdrsProfile A.header ∧ A.header.programCount ≤ maxSegments then
    if A.phdrs.any (·.kind == PT_INTERP) then
      some true
    else
      match A.phdrs.find? (·.kind == PT_DYNAMIC) with
      | none => some false
      | some ptDyn =>
        if dynamicTableMatchesLief bytes A ptDyn then
          match A.dynamic.find? (·.tag == DT_FLAGS_1) with
          | some d => some ((d.val &&& DF_1_PIE) != 0)
          | none => some false
        else
          none
  else
    none

/-- The projected `elf_headers` row of a parsed file, when it is in the modeled profile.
`Silmaril.Elf.parse` enforces `e_ident[EI_VERSION] = EV_CURRENT` (`1`). -/
def row? (path : String) (bytes : Silmaril.Formats.ELF.Bytes) (A : File) : Option HeaderRow := do
  let type ← fileTypeName? A.header.fileType
  let machine ← machineName? A.header.machine
  let version ← versionName? EV_CURRENT.toNat
  let isPie ← isPie? bytes A
  pure ⟨path, type, machine, version, A.header.entry, isPie⟩

/-- What the projection says about a file. -/
inductive Outcome where
  /-- The parse rejects the bytes. -/
  | invalid
  /-- The file parses, but its `elf_headers` row is outside the modeled profile. -/
  | unsupported
  /-- The `elf_headers` table for the file (one row). -/
  | rows (table : HeadersTable String)

/-- The rows, if any. -/
def Outcome.rows? : Outcome → Option (Rows String .headers)
  | .rows t => some t.rows
  | _ => none

/-- `elf_headers` of a parsed file with path `path` and bytes `bytes`. -/
def ofFile (path : String) (bytes : Silmaril.Formats.ELF.Bytes) (A : File) : Outcome :=
  match row? path bytes A with
  | some r => .rows ⟨[r]⟩
  | none => .unsupported

/-- `elf_headers` of the file `F` at path `path`. -/
def ofBlob (path : String) (F : Blob) : Outcome :=
  match parse F with
  | none => .invalid
  | some A => ofFile path F.bytes A

end Silmaril.Elf.Sqlelf.Headers
