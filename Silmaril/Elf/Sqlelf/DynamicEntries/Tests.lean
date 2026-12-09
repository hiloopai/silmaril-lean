module

public import Silmaril.Elf.Sqlelf.DynamicEntries.Defs
public import Silmaril.Elf.CAbi.Bridge.Fixtures

/-! # `elf_dynamic_entries` regressions

Closed by kernel reduction on small x86-64 ELF64 byte fixtures. Expected rows and outcomes were
checked against SQLELF `b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd` with LIEF `0.17.6` on the exact
same bytes (`docs/projects/sqlelf.md`):

* `basicDupesDebug`: `PT_LOAD`-wrapped `PT_DYNAMIC` with duplicate `DT_NEEDED` entries, `DT_STRTAB`,
  `DT_DEBUG` (spelled `"DEBUG_TAG"` in LIEF 0.17.6), `DT_FLAGS_1`, and terminating `DT_NULL`
  (emitted as `"NULL"`, with raw `d_un` values and order preserved);
* `nullNonzeroVal`: terminating `DT_NULL` carries its raw nonzero `d_un` word (`0x1234`);
* `entriesAfterNull`: entries after the first `DT_NULL` are ignored;
* `onlyDtNull`: a `PT_DYNAMIC` table containing only `DT_NULL` emits one `"NULL"` row;
* `twoPtDynamic`: when two `PT_DYNAMIC` segments are present, the first is selected;
* `fixture` (no `PT_DYNAMIC`) and `shtDynamicOnly` (`SHT_DYNAMIC` section without `PT_DYNAMIC`):
  both produce valid zero rows (`some []`), distinct from `unsupported` and `invalid`;
* explicit negative / out-of-profile cases:
  * `badMagic` -> `invalid` (`0`);
  * `unwrappedDynamic` (`PT_DYNAMIC` not wrapped by `PT_LOAD`) -> `unsupported` (`1`);
  * `noNullInPtDyn` (no `DT_NULL` inside `PT_DYNAMIC`'s `p_filesz`) -> `unsupported` (`1`);
  * `unknownTag` (`0x12345`) and `unassignedTag31` (`31`) -> `unsupported` (`1`, upstream raises
    `AttributeError`);
  * `procTagX8664` (`0x70000000`, processor-specific) -> `unsupported` (`1`);
  * `ia64OsTag` (`e_machine = 50` with `DT_FLAGS_1`) -> `unsupported` (`1`, upstream raises
    `AttributeError`).
-/

namespace Silmaril.Elf.Sqlelf.DynamicEntries.Tests

open Silmaril.Elf.CAbi.Bridge.Fixtures

/-- `bs` with the `w` bytes at `o` replaced by `v`, little-endian. -/
def setLE (bs : List Nat) (o w v : Nat) : List Nat :=
  bs.take o ++ le v w ++ bs.drop (o + w)

/-- An `Elf64_Phdr` record. -/
def phdr (kind flags offset vaddr paddr filesz memsz align : Nat) : List Nat :=
  le kind 4 ++ le flags 4 ++ le offset 8 ++ le vaddr 8 ++ le paddr 8 ++
    le filesz 8 ++ le memsz 8 ++ le align 8

/-- An `Elf64_Shdr` record. -/
def shdr (name kind flags addr offset size link info align entsize : Nat) : List Nat :=
  le name 4 ++ le kind 4 ++ le flags 8 ++ le addr 8 ++ le offset 8 ++
    le size 8 ++ le link 4 ++ le info 4 ++ le align 8 ++ le entsize 8

/-- A minimal ELF64 LE header. -/
def ehdr (etype emach phnum shoff shnum shstrndx : Nat) : List Nat :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ le 0 8 ++
  le etype 2 ++ le emach 2 ++ le 1 4 ++ le 0x1000 8 ++
  le 64 8 ++ le shoff 8 ++ le 0 4 ++
  le 64 2 ++ le 56 2 ++ le phnum 2 ++ le 64 2 ++ le shnum 2 ++ le shstrndx 2

/-- One raw `Elf64_Dyn` record (`d_tag`, `d_un`). -/
def dynEntry (tag val : Nat) : List Nat :=
  le tag 8 ++ le val 8

/-- A wrapped `ET_DYN` fixture with `PT_LOAD` covering `PT_DYNAMIC` and an appended string table. -/
def wrappedDynFixture (entries : List (Nat × Nat)) (extraAfter : List Nat := [])
    (dynFilesz? : Option Nat := none) (emach : Nat := 0x3e)
    (strtab : List Nat := [0, 108, 105, 98, 102, 111, 111, 46, 115, 111, 0,
                           108, 105, 98, 98, 97, 114, 46, 115, 111, 0]) : List Nat :=
  let dynBytes := (entries.map fun (t, v) => dynEntry t v).flatten
  let dynOff := 64 + 56 * 2
  let total := dynOff + dynBytes.length + extraAfter.length + strtab.length
  let fsz := dynFilesz?.getD dynBytes.length
  ehdr 3 emach 2 0 0 0 ++
  phdr 1 5 0 0 0 total total 0x1000 ++
  phdr 2 6 dynOff dynOff dynOff fsz fsz 8 ++
  dynBytes ++ extraAfter ++ strtab

/-- The `elf_dynamic_entries` rows of a byte list at `/fixture.elf`. -/
def rowsOf (bs : List Nat) : Option (List DynamicEntryRow) :=
  (ofBlob "/fixture.elf" (Silmaril.Elf.CAbi.Bridge.Fixtures.blob bs)).rows?

/-- The outcome of a byte list as a tag: 0 invalid, 1 unsupported, 2 rows. -/
def tagOf (bs : List Nat) : Nat :=
  match ofBlob "/fixture.elf" (Silmaril.Elf.CAbi.Bridge.Fixtures.blob bs) with
  | .invalid => 0
  | .unsupported => 1
  | .rows _ => 2

/-! ## Representative positive fixtures -/

/-- Duplicate `DT_NEEDED`, `DT_STRTAB`, `DT_DEBUG` (`"DEBUG_TAG"`), `DT_FLAGS_1`, and `DT_NULL`. -/
def basicDupesDebug : List Nat :=
  wrappedDynFixture [
    (1, 1),
    (1, 11),
    (5, 272),
    (21, 0x100),
    (0x6ffffffb, 0x08000000),
    (0, 0)
  ]

example : rowsOf basicDupesDebug = some [
    ⟨"/fixture.elf", "NEEDED", 1⟩,
    ⟨"/fixture.elf", "NEEDED", 11⟩,
    ⟨"/fixture.elf", "STRTAB", 272⟩,
    ⟨"/fixture.elf", "DEBUG_TAG", 0x100⟩,
    ⟨"/fixture.elf", "FLAGS_1", 0x08000000⟩,
    ⟨"/fixture.elf", "NULL", 0⟩
  ] := by
  decide +kernel

/-- Terminating `DT_NULL` with nonzero `d_un = 0x1234`. -/
def nullNonzeroVal : List Nat :=
  wrappedDynFixture [(10, 21), (0, 0x1234)]

example : rowsOf nullNonzeroVal = some [
    ⟨"/fixture.elf", "STRSZ", 21⟩,
    ⟨"/fixture.elf", "NULL", 0x1234⟩
  ] := by
  decide +kernel

/-- Entries after the first `DT_NULL` are ignored. -/
def entriesAfterNull : List Nat :=
  wrappedDynFixture [(10, 21), (0, 0), (21, 0x999)]

example : rowsOf entriesAfterNull = some [
    ⟨"/fixture.elf", "STRSZ", 21⟩,
    ⟨"/fixture.elf", "NULL", 0⟩
  ] := by
  decide +kernel

/-- A `PT_DYNAMIC` table containing only `DT_NULL` emits one row. -/
def onlyDtNull : List Nat :=
  wrappedDynFixture [(0, 0)]

example : rowsOf onlyDtNull = some [⟨"/fixture.elf", "NULL", 0⟩] := by
  decide +kernel

/-- Two `PT_DYNAMIC` segments: the first is selected. -/
def twoPtDynamic : List Nat :=
  let d1 := dynEntry 10 1 ++ dynEntry 0 0
  let d2 := dynEntry 10 2 ++ dynEntry 0 0
  let off1 := 64 + 56 * 3
  let off2 := off1 + 32
  let tot := off2 + 32
  ehdr 3 0x3e 3 0 0 0 ++
  phdr 1 5 0 0 0 tot tot 0x1000 ++
  phdr 2 6 off1 off1 off1 32 32 8 ++
  phdr 2 6 off2 off2 off2 32 32 8 ++
  d1 ++ d2

example : rowsOf twoPtDynamic = some [
    ⟨"/fixture.elf", "STRSZ", 1⟩,
    ⟨"/fixture.elf", "NULL", 0⟩
  ] := by
  decide +kernel

/-! ## Valid zero rows (distinct from `unsupported` and `invalid`) -/

/-- The base `fixture` has no `PT_DYNAMIC` segment: valid zero rows. -/
example : rowsOf fixture = some [] := by decide +kernel

/-- `SHT_DYNAMIC` section without `PT_DYNAMIC` segment: valid zero rows. -/
def shtDynamicOnly : List Nat :=
  let dynBytes := dynEntry 10 21 ++ dynEntry 0 0
  -- "\0.dynamic\0.shstrtab\0" (20 bytes)
  let shstrtab : List Nat :=
    [0, 46, 100, 121, 110, 97, 109, 105, 99, 0, 46, 115, 104, 115, 116, 114, 116, 97, 98, 0]
  ehdr 3 0x3e 1 172 3 2 ++
  phdr 1 5 0 0 0 172 172 0x1000 ++
  dynBytes ++ shstrtab ++
  shdr 0 0 0 0 0 0 0 0 0 0 ++
  shdr 1 6 3 120 120 32 0 0 8 16 ++
  shdr 10 3 0 0 152 20 0 0 1 0

example : rowsOf shtDynamicOnly = some [] := by decide +kernel

/-! ## Negative and out-of-profile fixtures (`invalid` vs `unsupported`) -/

/-- Broken ELF magic: rejected by `Silmaril.Elf.parse` (`invalid`). -/
def badMagic : List Nat := setLE fixture 1 3 0x5a5958

example : tagOf badMagic = 0 := by decide +kernel

/-- `PT_DYNAMIC` not wrapped by any `PT_LOAD`: parses, but `unsupported` (LIEF yields `[]`). -/
def unwrappedDynamic : List Nat :=
  ehdr 3 0x3e 1 0 0 0 ++
  phdr 2 6 120 120 120 32 32 8 ++
  dynEntry 10 21 ++ dynEntry 0 0

example : tagOf unwrappedDynamic = 1 := by decide +kernel

/-- No `DT_NULL` inside `PT_DYNAMIC`'s `p_filesz`: parses, but `unsupported` (LIEF reads past
`p_filesz` into the wrapping `PT_LOAD` segment). -/
def noNullInPtDyn : List Nat :=
  wrappedDynFixture [(10, 21)] (extraAfter := dynEntry 21 0x42 ++ dynEntry 0 0)
    (dynFilesz? := some 16)

example : tagOf noNullInPtDyn = 1 := by decide +kernel

/-- Unknown tag `0x12345`: parses, but `unsupported` (upstream raises `AttributeError`). -/
def unknownTag : List Nat :=
  wrappedDynFixture [(0x12345, 7), (0, 0)]

example : tagOf unknownTag = 1 := by decide +kernel

/-- Unassigned tag `31`: parses, but `unsupported` (upstream raises `AttributeError`). -/
def unassignedTag31 : List Nat :=
  wrappedDynFixture [(31, 7), (0, 0)]

example : tagOf unassignedTag31 = 1 := by decide +kernel

/-- Processor-range tag `0x70000000` on x86-64: parses, but `unsupported`. -/
def procTagX8664 : List Nat :=
  wrappedDynFixture [(0x70000000, 7), (0, 0)]

example : tagOf procTagX8664 = 1 := by decide +kernel

/-- OS-specific tag `DT_FLAGS_1` on `EM_IA_64` (`50`): parses, but `unsupported` (LIEF shifts
OS-specific tags by `IA_64_DISC`, causing upstream `AttributeError`). -/
def ia64OsTag : List Nat :=
  wrappedDynFixture [(0x6ffffffb, 1), (0, 0)] (emach := 50)

example : tagOf ia64OsTag = 1 := by decide +kernel

end Silmaril.Elf.Sqlelf.DynamicEntries.Tests
