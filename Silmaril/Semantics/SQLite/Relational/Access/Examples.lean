module

public import Silmaril.Semantics.SQLite.Relational.Access.Thms

/-!
# Checked examples for syntactic resource access maps

Exercises every statement kind across scopes:

* § 1. Point-read SELECT (the existing tiny SELECT fragment)
* § 2. Multi-column SELECT
* § 3. SELECT * (wildcard)
* § 4. INSERT with explicit columns
* § 5. INSERT ... SELECT (cross-table)
* § 6. UPDATE with read and write sets
* § 7. DELETE with predicate reads
* § 8. DDL (CREATE TABLE)
* § 9. Dynamic SQL / opaque UDF
* § 10. Cross-database access
* § 11. Union of multiple access maps
* § 12. Transport (renaming columns)
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Access.Examples

open Silmaril.SQLite.Relational.Access

-- ============================================================
-- § 1. Point-read SELECT: SELECT name FROM users WHERE rowid = ?1
-- ============================================================

private def pointReadEx : AccessMap := ofPointRead "main" "users" "name"

/-- The point-read map mentions exactly one table. -/
example : pointReadEx.touchedTables.length = 1 := rfl

/-- The point-read map is read-only. -/
example : pointReadEx.isReadOnly = true := ofPointRead_isReadOnly ..

/-- Column `name` is in the read set. -/
example : ColumnAccess.explicit "name" ∈ pointReadEx.readsOf ⟨"main", "users"⟩ :=
  ofPointRead_reads_explicit ..

/-- Rowset is in the read set (rowid predicate). -/
example : ColumnAccess.rowset ∈ pointReadEx.readsOf ⟨"main", "users"⟩ :=
  ofPointRead_reads_rowset ..

/-- No writes. -/
example : (pointReadEx.writesOf ⟨"main", "users"⟩).isEmpty = true :=
  ofPointRead_no_writes ..

-- ============================================================
-- § 2. Multi-column SELECT: SELECT name, email FROM users
-- ============================================================

private def multiColSelect : AccessMap := selectColumns "main" "users" ["name", "email"]

/-- Read-only. -/
example : multiColSelect.isReadOnly = true := by
  simp only [multiColSelect, selectColumns, AccessMap.ofTable, AccessMap.isReadOnly,
             List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true,
             Bool.true_eq, ite_true,
             TableAccess.readOnly, ColumnSet.empty, ColumnSet.isEmpty, List.isEmpty]

-- ============================================================
-- § 3. SELECT * FROM users
-- ============================================================

private def wildcardSelect : AccessMap := selectWildcard "main" "users"

/-- Read-only. -/
example : wildcardSelect.isReadOnly = true := selectWildcard_isReadOnly ..

-- ============================================================
-- § 4. INSERT INTO users (name, email) VALUES (?, ?)
-- ============================================================

private def insertEx : AccessMap := insertColumns "main" "users" ["name", "email"]

-- ============================================================
-- § 5. INSERT INTO users (name) SELECT name FROM contacts
-- ============================================================

private def insertSelectEx : AccessMap :=
  insertColumns "main" "users" ["name"]
    (selectColumns "main" "contacts" ["name"])

-- ============================================================
-- § 6. UPDATE users SET name = ? WHERE id = ?
-- ============================================================

private def updateEx : AccessMap := updateAccess "main" "users" ["name"] ["id"]

-- ============================================================
-- § 7. DELETE FROM users WHERE id = ?
-- ============================================================

private def deleteEx : AccessMap := deleteAccess "main" "users" ["id"]

/-- Rowset write (row removal). -/
example : ColumnAccess.rowset ∈ (deleteEx.writesOf ⟨"main", "users"⟩) :=
  deleteAccess_writes_rowset ..

-- ============================================================
-- § 8. CREATE TABLE t (...)
-- ============================================================

private def createEx : AccessMap := ddlAccess "main" "new_table"

/-- Schema write. -/
example : ColumnAccess.schema ∈ (createEx.writesOf ⟨"main", "new_table"⟩) :=
  ddlAccess_writes_schema ..

-- ============================================================
-- § 9. Dynamic SQL / opaque UDF
-- ============================================================

private def dynamicEx : AccessMap := opaqueAccess "main" "data" "dynamic SQL"

-- ============================================================
-- § 10. Cross-database access: main.users + temp.cache
-- ============================================================

private def crossDbEx : AccessMap :=
  selectColumns "main" "users" ["name"] ++
  selectColumns "temp" "cache" ["key", "value"]

-- ============================================================
-- § 11. Union of multiple access maps
-- ============================================================

private def unionEx : AccessMap :=
  selectColumns "main" "users" ["name"] ++
  updateAccess "main" "users" ["email"] ["id"]

-- ============================================================
-- § 12. Transport: rename column
-- ============================================================

/-- Rename column `name` to `full_name` in `users`. -/
private def colRenaming : Renaming where
  tableRenaming := ⟨_root_.id⟩
  columnRenaming := fun _ => ⟨fun c => if c == "name" then "full_name" else c⟩

private def renamedSelect : AccessMap :=
  (selectColumns "main" "users" ["name"]).transport colRenaming

/-- Rename table `users` to `people`. -/
private def tableRenaming : Renaming where
  tableRenaming := ⟨fun t =>
    if t == ⟨"main", "users"⟩ then ⟨"main", "people"⟩ else t⟩
  columnRenaming := fun _ => ⟨_root_.id⟩

private def renamedTable : AccessMap :=
  (selectColumns "main" "users" ["name"]).transport tableRenaming

/-- After renaming, the table is `people`. -/
example : renamedTable.touchedTables = [⟨"main", "people"⟩] := rfl

-- ============================================================
-- § 13. Classified access examples
-- ============================================================

/-- A SELECT is classified as `select`. -/
private def classifiedSelect : ClassifiedAccess :=
  ⟨.select, selectColumns "main" "users" ["name", "email"]⟩

/-- An INSERT is classified as `insert`. -/
private def classifiedInsert : ClassifiedAccess :=
  ⟨.insert, insertColumns "main" "users" ["name"]⟩

/-- An UPDATE is classified as `update`. -/
private def classifiedUpdate : ClassifiedAccess :=
  ⟨.update, updateAccess "main" "users" ["name"] ["id"]⟩

/-- A DELETE is classified as `delete`. -/
private def classifiedDelete : ClassifiedAccess :=
  ⟨.delete, deleteAccess "main" "users" ["id"]⟩

/-- A DDL is classified as `ddl`. -/
private def classifiedDDL : ClassifiedAccess :=
  ⟨.ddl, ddlAccess "main" "new_table"⟩

end Silmaril.SQLite.Relational.Access.Examples
