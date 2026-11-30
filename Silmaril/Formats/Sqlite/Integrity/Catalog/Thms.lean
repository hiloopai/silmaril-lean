module
public import Silmaril.Formats.Sqlite.Integrity.Catalog.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Index

public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- The catalog check decides `CatalogValid`, with ownership decided by sorting. -/
theorem catalogOk_iff (db : Database) (objects : List Object) :
    catalogOk db objects = true ↔ CatalogValid db objects :=
  Proofs.Formats.Sqlite.Integrity.catalogOk_iff db objects

end Silmaril.Formats.Sqlite.Integrity
