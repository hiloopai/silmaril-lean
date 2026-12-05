module

public import Silmaril.Elf.Sqlelf.SectionsSql.Defs
public import Silmaril.Elf.Sqlelf.Sections.Thms
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Thms
public import Mathlib.Data.List.Forall2
import Silmaril.Proofs.Elf.Sqlelf.SectionsSql.Basic
import Mathlib.Tactic.FinCases

/-! # SQLELF `elf_sections` as a checked SQLite table: what is proved

PROVED (standard axioms):

* Schema. `tableName` and the column names are SQLELF's `sqlSchema .sections`, in order
  (`tableName_eq`, `columnNames_eq`). Every column has the type SQLite resolves for no declared
  type (`columnType_eq_resolve`), so it stores any value unchanged (`columnType_store`). Each name
  resolves to its column and `rowid` resolves to the rowid (`findColumn_columnName`,
  `resolvesRowId_rowid`). The cells have the storage classes SQLELF emits (`cells_storage`).
* Cells. `encodeRow` succeeds exactly when `offset` and `size` are below `2 ^ 63`
  (`encodeRow_isOk_iff`), and then gives `Encodes` cells (`encodeRow_ok_iff`). `decodeRow` reads
  the row back from them (`decodeRow_of_encodes`).
* Tables. `ofRows` gives a checked table exactly when there are fewer than `2 ^ 63` rows and every
  integer is in range (`ofRows_isOk_iff`). Its rows are the input rows one for one, in order, with
  rowids `1, 2, …` (`ofRows_ok`). No row is dropped or added and no value truncated. Zero rows
  give a table with zero rows (`ofRows_nil`).
* Bytes. `ofBlob` is `invalid` exactly when the ELF parse rejects the bytes
  (`ofBlob_invalid_iff`), `unsupported` exactly when `Sections.ofBlob` is
  (`ofBlob_unsupported_iff`), and `overflow` exactly when the rows exist but some integer or the
  row count is out of range (`ofBlob_overflow_iff`). Only a `table` has a snapshot
  (`snapshot?_eq_some_iff`). A snapshot's table matches the parsed sections one for one
  (`ofBlob_snapshot`), and an empty section table gives a present table with zero rows
  (`ofBlob_rows_nil`). The snapshot passes the D2 foreign-key check (`checkedSnapshot`).
* Query. D3's `CatalogExecutor.execute` admits `SELECT <column> FROM elf_sections WHERE rowid = ?1`
  for every column and returns the checked lookup (`execute_pointRead`): row `j` has rowid
  `j + 1` and the cell of the source row (`ofRows_lookup_some`), and other rowids select no row
  (`ofRows_lookup_none`).

NOT CLAIMED. The table is the SQLite logical snapshot of D2, not SQLite's file format or the
native engine. Agreement with SQLELF is checked on the fixtures of `Tests`, not proved.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.SectionsSql

open Silmaril.SQLite.Relational
open Silmaril.Elf (Parses parse)
open Silmaril.X86.Link (Blob)

/-! ## Schema -/

theorem tableName_eq : tableName = "elf_sections" := rfl

theorem columnNames_eq :
    List.ofFn columnName = (sqlSchema .sections).columns.map SqlColumn.name := rfl

/-- The type SQLite gives a column declared with no type name. -/
theorem columnType_eq_resolve : DeclaredColumnType.resolve .dynamic none = some columnType := rfl

theorem schema_kind (i : schema.Index) : schema.kind i = columnType := rfl

/-- BLOB affinity: every value is stored as it is. -/
theorem columnType_store (v : SqlValue) :
    (columnType.store ValueModel.sqlValue v).map Subtype.val = some v := by
  cases v <;> rfl

theorem findColumn_columnName (i : Fin 6) : schema.findColumn (columnName i) = some i := by
  fin_cases i <;> rfl

theorem resolvesRowId_rowid : schema.resolvesRowId "rowid" = true := rfl

/-- The cells have the storage classes of SQLELF's declaration, column by column. -/
theorem cells_storage (r : SectionRow) (offset size : Int64) :
    List.ofFn (fun i => (cells r offset size i).storageClass) =
      (sqlSchema .sections).columns.map SqlColumn.storage := rfl

/-! ## Cells -/

theorem sqlInt?_eq_some_iff {n : Nat} {x : Int64} : sqlInt? n = some x ↔ x.toInt = n :=
  Proofs.Elf.Sqlelf.SectionsSql.sqlInt?_eq_some_iff

theorem encodeRow_ok_iff {i : Nat} {r : SectionRow} {v : Fin 6 → SqlValue} :
    encodeRow i r = .ok v ↔ Encodes r v :=
  Proofs.Elf.Sqlelf.SectionsSql.encodeRow_ok_iff

theorem encodeRow_isOk_iff {i : Nat} {r : SectionRow} :
    (∃ v, encodeRow i r = .ok v) ↔ r.offset < 2 ^ 63 ∧ r.size < 2 ^ 63 :=
  Proofs.Elf.Sqlelf.SectionsSql.encodeRow_isOk_iff

/-- The encoding is lossless. -/
theorem decodeRow_of_encodes {r : SectionRow} {v : Fin 6 → SqlValue} (h : Encodes r v) :
    decodeRow v = some r :=
  Proofs.Elf.Sqlelf.SectionsSql.encodes_decodeRow h

/-! ## Tables -/

theorem ofRows_isOk_iff {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow} :
    (∃ t, ofRows sem rows = .ok t) ↔
      rows.length < 2 ^ 63 ∧ ∀ r ∈ rows, r.offset < 2 ^ 63 ∧ r.size < 2 ^ 63 :=
  Proofs.Elf.Sqlelf.SectionsSql.ofRows_isOk_iff

/-- The table's rows are the input rows, one for one and in order, with rowids `1, 2, …`. -/
theorem ofRows_ok {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow}
    {t : Table sem} (h : ofRows sem rows = .ok t) :
    List.Forall₂ (fun row r => Encodes r row.get) t.rows rows ∧
      t.rows.map TableRow.rowId? = (List.range' 1 rows.length).map fun j => some (Int64.ofNat j) :=
  Proofs.Elf.Sqlelf.SectionsSql.ofRows_ok h

theorem ofRows_nil (sem : TableSemantics SqlValue Affinity Expr) :
    ∃ t, ofRows sem [] = .ok t ∧ t.rows = [] :=
  Proofs.Elf.Sqlelf.SectionsSql.ofRows_nil sem

/-! ## From bytes -/

theorem ofBlob_invalid_iff (sem : TableSemantics SqlValue Affinity Expr) (path : String)
    (F : Blob) : ofBlob sem path F = .invalid ↔ parse F = none :=
  Proofs.Elf.Sqlelf.SectionsSql.ofBlob_invalid_iff sem path F

theorem ofBlob_unsupported_iff (sem : TableSemantics SqlValue Affinity Expr) (path : String)
    (F : Blob) : ofBlob sem path F = .unsupported ↔ Sections.ofBlob path F = .unsupported :=
  Proofs.Elf.Sqlelf.SectionsSql.ofBlob_unsupported_iff sem path F

theorem ofBlob_overflow_iff {sem : TableSemantics SqlValue Affinity Expr} {path : String}
    {F : Blob} : (∃ e, ofBlob sem path F = .overflow e) ↔
      ∃ st, Sections.ofBlob path F = .rows st ∧
        (2 ^ 63 ≤ st.rows.length ∨
          ∃ r ∈ st.rows, 2 ^ 63 ≤ r.offset ∨ 2 ^ 63 ≤ r.size) :=
  Proofs.Elf.Sqlelf.SectionsSql.ofBlob_overflow_iff

theorem ofBlob_table_iff {sem : TableSemantics SqlValue Affinity Expr} {path : String} {F : Blob}
    {t : Table sem} :
    ofBlob sem path F = .table t ↔
      ∃ st, Sections.ofBlob path F = .rows st ∧ ofRows sem st.rows = .ok t :=
  Proofs.Elf.Sqlelf.SectionsSql.ofBlob_table_iff

/-- Only a `table` has a database. -/
theorem snapshot?_eq_some_iff {sem : TableSemantics SqlValue Affinity Expr} {o : Outcome sem}
    {s : Snapshot ValueModel.sqlValue sem} :
    o.snapshot? = some s ↔ ∃ t, o = .table t ∧ s = snapshot t :=
  Proofs.Elf.Sqlelf.SectionsSql.snapshot?_eq_some_iff

/-- Bytes the ELF parse rejects have no database. -/
theorem snapshot?_of_parse_none {sem : TableSemantics SqlValue Affinity Expr} {path : String}
    {F : Blob} (h : parse F = none) : (ofBlob sem path F).snapshot? = none := by
  rw [(ofBlob_invalid_iff sem path F).mpr h]; rfl

theorem snapshot_tables {sem : TableSemantics SqlValue Affinity Expr} (t : Table sem) :
    (snapshot t).tables tableName = some ⟨schema, t⟩ :=
  Proofs.Elf.Sqlelf.SectionsSql.snapshot_tables t

/-- The bytes-to-snapshot theorem: a database comes from a parse of the file, and its
`elf_sections` rows are the parsed sections' rows, one for one and in order, with rowids
`1, 2, …`. -/
theorem ofBlob_snapshot {sem : TableSemantics SqlValue Affinity Expr} {path : String} {F : Blob}
    {s : Snapshot ValueModel.sqlValue sem} (h : (ofBlob sem path F).snapshot? = some s) :
    ∃ A, Parses F A ∧ ∃ t : Table sem, s = snapshot t ∧
      List.Forall₂
        (fun row sec => ∃ r, Sections.row? path F.bytes sec = some r ∧ Encodes r row.get)
        t.rows A.sections ∧
      t.rows.map TableRow.rowId? =
        (List.range' 1 A.sections.length).map fun j => some (Int64.ofNat j) :=
  Proofs.Elf.Sqlelf.SectionsSql.ofBlob_snapshot h

/-- An empty section table gives a present table with zero rows, unlike `invalid`,
`unsupported` and `overflow`, which give no table at all. -/
theorem ofBlob_rows_nil {sem : TableSemantics SqlValue Affinity Expr} {path : String} {F : Blob}
    {st : SectionsTable String} (h : Sections.ofBlob path F = .rows st) (hnil : st.rows = []) :
    ∃ t, ofBlob sem path F = .table t ∧ t.rows = [] :=
  Proofs.Elf.Sqlelf.SectionsSql.ofBlob_rows_nil h hnil

theorem snapshot_foreignKeysValid {sem : TableSemantics SqlValue Affinity Expr} (t : Table sem) :
    (snapshot t).ForeignKeysValid :=
  Proofs.Elf.Sqlelf.SectionsSql.snapshot_foreignKeysValid t

/-- The snapshot as a D2 `CheckedSnapshot`. -/
def checkedSnapshot {sem : TableSemantics SqlValue Affinity Expr} (t : Table sem) :
    CheckedSnapshot ValueModel.sqlValue sem :=
  ⟨snapshot t, snapshot_foreignKeysValid t⟩

/-! ## The D3 point read -/

/-- D3 admits the point read of every column and returns its checked lookup. -/
theorem execute_pointRead {sem : TableSemantics SqlValue Affinity Expr} (t : Table sem)
    (c : Fin 6) (k : Int64) :
    CatalogExecutor.execute sem (connection (snapshot t)) (pointRead (columnName c) k) =
      (.statement (.ok ⟨columnName c, CatalogExecutor.Target.lookup ⟨schema, c, t⟩ k⟩),
        connection (snapshot t)) :=
  Proofs.Elf.Sqlelf.SectionsSql.execute_pointRead t c k

/-- Rowid `j + 1` selects the cell of row `j`. -/
theorem ofRows_lookup_some {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow}
    {t : Table sem} (h : ofRows sem rows = .ok t) {j : Nat} (hj : j < rows.length)
    {v : Fin 6 → SqlValue} (hv : Encodes rows[j] v) (c : Fin 6) :
    CatalogExecutor.Target.lookup ⟨schema, c, t⟩ (Int64.ofNat (j + 1)) = some (v c) :=
  Proofs.Elf.Sqlelf.SectionsSql.ofRows_lookup_some h hj hv c

/-- Any other rowid selects no row. -/
theorem ofRows_lookup_none {sem : TableSemantics SqlValue Affinity Expr} {rows : List SectionRow}
    {t : Table sem} (h : ofRows sem rows = .ok t) {k : Int64}
    (hk : ∀ j < rows.length, k ≠ Int64.ofNat (j + 1)) (c : Fin 6) :
    CatalogExecutor.Target.lookup ⟨schema, c, t⟩ k = none :=
  Proofs.Elf.Sqlelf.SectionsSql.ofRows_lookup_none h hk c

end Silmaril.Elf.Sqlelf.SectionsSql
