module

public import Silmaril.Elf.Sqlelf.SectionsSql.Defs
public import Silmaril.Elf.CAbi.Bridge.Fixtures

/-! # `elf_sections` as a SQLite table: regressions

Closed by kernel reduction on `Silmaril.Elf.CAbi.Bridge.Fixtures.fixture` and byte variants. The
expected rowids and cells are the output of SQLELF `b6546b0` with LIEF 0.17.6 on the same bytes
(`docs/projects/sqlelf.md`), queried with
`select rowid, path, name, offset, size, type, content from elf_sections`:

* the fixture's table: rowids 1 to 4, `TEXT`, `INTEGER` and `BLOB` cells;
* the D3 point read `SELECT <column> FROM elf_sections WHERE rowid = ?1` on that table, including
  a rowid with no row;
* no section table: a table with zero rows (the point read returns no row, not an error);
* bad magic: `invalid`, with no snapshot;
* `.text` at `sh_offset = 2 ^ 63 - 1`: a table with the largest `INTEGER`;
* `.text` at `sh_offset = 2 ^ 63`: `overflow` in row 1, column `offset`, with no snapshot
  (upstream raises `OverflowError: int too big to convert` and creates no table);
* an unknown section type: `unsupported`, with no snapshot.
-/

namespace Silmaril.Elf.Sqlelf.SectionsSql.Tests

open Silmaril.SQLite.Relational
open Silmaril.Elf.CAbi.Bridge.Fixtures

/-- `bs` with the `w` bytes at `o` replaced by `v`, little-endian. -/
def setLE (bs : List Nat) (o w v : Nat) : List Nat :=
  bs.take o ++ le v w ++ bs.drop (o + w)

/-- The bridge outcome of a byte list at `/fixture.elf`. -/
def outcomeOf (bs : List Nat) : Outcome semantics :=
  ofBlob semantics "/fixture.elf" (Silmaril.Elf.CAbi.Bridge.Fixtures.blob bs)

/-- The outcome as a tag: 0 invalid, 1 unsupported, 2 overflow, 3 table. -/
def tagOf (bs : List Nat) : Nat :=
  match outcomeOf bs with
  | .invalid => 0
  | .unsupported => 1
  | .overflow _ => 2
  | .table _ => 3

/-- The overflow reason, if any. -/
def overflowOf (bs : List Nat) : Option Overflow :=
  match outcomeOf bs with
  | .overflow e => some e
  | _ => none

/-- The rowids and cells of the table, if any. -/
def tableOf (bs : List Nat) : Option (List (Option Int64 × List SqlValue)) :=
  match outcomeOf bs with
  | .table t => some (t.rows.map fun row => (row.rowId?, List.ofFn row.get))
  | _ => none

/-- Run `SELECT <column> FROM elf_sections WHERE rowid = ?1` through the D3 executor on the
snapshot of a byte list. `none` when there is no snapshot. -/
def query (bs : List Nat) (column : String) (rowid : Int64) :
    Option (CheckedReply (CatalogExecutor.profile semantics)) :=
  (outcomeOf bs).snapshot?.map fun s =>
    (CatalogExecutor.execute semantics (connection s) (pointRead column rowid)).1

/-- The selected cell of a successful point read: `some none` for no row. -/
def cellOf (bs : List Nat) (column : String) (rowid : Int64) : Option (Option SqlValue) :=
  match query bs column rowid with
  | some (.statement (.ok r)) => if r.label = column then some r.cell else none
  | _ => none

def bytes (l : List Nat) : ByteArray := ⟨(l.map Nat.toUInt8).toArray⟩

/-! ## The fixture: upstream's rowids and cells -/

example : tableOf fixture = some
    [(some 1, [text "/fixture.elf", text "", .integer 0, .integer 0, text "SHT_NULL_",
        .blob ByteArray.empty]),
     (some 2, [text "/fixture.elf", text ".text", .integer 120, .integer 4, text "PROGBITS",
        .blob (bytes [0x90, 0x90, 0x90, 0xc3])]),
     (some 3, [text "/fixture.elf", text ".shstrtab", .integer 124, .integer 22, text "STRTAB",
        .blob (bytes shstrtab)]),
     (some 4, [text "/fixture.elf", text ".bss", .integer 146, .integer 16, text "NOBITS",
        .blob (bytes (List.replicate 16 0))])] := by
  decide +kernel

/-! ## D3 point reads on the fixture's snapshot -/

/-- `SELECT content FROM elf_sections WHERE rowid = 2` gives `X'909090C3'` upstream. -/
example : cellOf fixture "content" 2 = some (some (.blob (bytes [0x90, 0x90, 0x90, 0xc3]))) := by
  decide +kernel

example : cellOf fixture "offset" 3 = some (some (.integer 124)) := by decide +kernel

example : cellOf fixture "type" 1 = some (some (text "SHT_NULL_")) := by decide +kernel

/-- No row has rowid 5: an empty result, not an error. -/
example : cellOf fixture "name" 5 = some none := by decide +kernel

/-- An unknown column is D3's preparation error. -/
example : (match query fixture "flags" 1 with
    | some (.statement (.error (.prepare (.missingColumn "elf_sections" "flags")))) => true
    | _ => false) = true := by
  decide +kernel

/-! ## Zero rows, invalid bytes, overflow and unsupported files are distinct -/

/-- No section table: `e_shoff = 0`, `e_shnum = 0`, `e_shstrndx = 0`. -/
def noSections : List Nat := setLE (setLE (setLE fixture 40 8 0) 60 2 0) 62 2 0

example : tableOf noSections = some [] := by decide +kernel

/-- The zero-row table is present and queryable. -/
example : cellOf noSections "content" 1 = some none := by decide +kernel

/-- A broken ELF magic number. -/
def badMagic : List Nat := setLE fixture 1 3 0x5a5958

example : tagOf badMagic = 0 := by decide +kernel

example : query badMagic "content" 1 = none := by decide +kernel

/-- `.text` with `sh_offset = 2 ^ 63 - 1`, the largest SQLite `INTEGER`. -/
def maxOffset : List Nat := setLE fixture (152 + 64 + 24) 8 (2 ^ 63 - 1)

example : cellOf maxOffset "offset" 2 = some (some (.integer Int64.maxValue)) := by decide +kernel

/-- `.text` with `sh_offset = 2 ^ 63`, one past it. -/
def bigOffset : List Nat := setLE fixture (152 + 64 + 24) 8 (2 ^ 63)

example : overflowOf bigOffset = some (.cell 1 2 (2 ^ 63)) := by decide +kernel

example : query bigOffset "content" 1 = none := by decide +kernel

/-- `.bss` with section type `0x12345`. -/
example : tagOf (fixtureWith 0x12345 64 56 1) = 1 := by decide +kernel

example : query (fixtureWith 0x12345 64 56 1) "content" 1 = none := by decide +kernel

end Silmaril.Elf.Sqlelf.SectionsSql.Tests
