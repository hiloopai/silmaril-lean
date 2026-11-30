module
public import Silmaril.Formats.Sqlite.Integrity.Index.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Index

public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- Comparing the index with its sorted expected entries decides
correspondence: same multiset, strictly ascending. -/
theorem indexOk_iff (db : Database) (objects : List Object) (index : Object × IndexDef) :
    indexOk db objects index = true ↔ IndexCorresponds db objects index :=
  Proofs.Formats.Sqlite.Integrity.indexOk_iff db objects index

/-- Comparing neighbours of the sorted NULL-free keys decides UNIQUE. -/
theorem uniqueOk_iff (db : Database) (objects : List Object) (index : Object × IndexDef) :
    uniqueOk db objects index = true ↔ UniqueHolds db objects index :=
  Proofs.Formats.Sqlite.Integrity.uniqueOk_iff db objects index

end Silmaril.Formats.Sqlite.Integrity
