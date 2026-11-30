module
public import Silmaril.Formats.Sqlite.Integrity.Index.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Index

public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- Comparing neighbours decides format-level index order. -/
theorem indexOrderOk_iff (db : Database) (index : Object × IndexDef) :
    indexOrderOk db index = true ↔ IndexOrdered db index :=
  Proofs.Formats.Sqlite.Integrity.indexOrderOk_iff db index

/-- Distinct rowids give distinct expected entries. -/
theorem expectedEntries_nodup {db : Database} {objects : List Object}
    {index : Object × IndexDef} {table : Object × TableDef}
    (found : indexTable? objects index.1 = some table)
    (rowids : (tableRows db table).Pairwise fun a b => a.rowid ≠ b.rowid) :
    (expectedEntries db objects index).Nodup :=
  Proofs.Formats.Sqlite.Integrity.expectedEntries_nodup found rowids

/-- Equal counts and per-row membership force multiset equality under the
restricted exact keys: stock SQLite's lack of an extra-entry scan loses
nothing here. -/
theorem indexCorresponds_of_count_membership {db : Database} {objects : List Object}
    {index : Object × IndexDef} {table : Object × TableDef}
    (found : indexTable? objects index.1 = some table)
    (supported : KeysSupported db objects index)
    (rowids : (tableRows db table).Pairwise fun a b => a.rowid ≠ b.rowid)
    (count : IndexCountMatches db objects index) (membership : IndexMembership db objects index) :
    IndexCorresponds db objects index :=
  Proofs.Formats.Sqlite.Integrity.indexCorresponds_of_count_membership found supported rowids
    count membership

/-- Comparing neighbours of the sorted NULL-free keys decides UNIQUE. -/
theorem uniqueOk_iff (db : Database) (objects : List Object) (index : Object × IndexDef) :
    uniqueOk db objects index = true ↔ UniqueHolds db objects index :=
  Proofs.Formats.Sqlite.Integrity.uniqueOk_iff db objects index

end Silmaril.Formats.Sqlite.Integrity
