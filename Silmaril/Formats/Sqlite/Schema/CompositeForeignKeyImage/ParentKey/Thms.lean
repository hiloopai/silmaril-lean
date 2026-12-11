module

public import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Thms
public import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey.Binding

public section

namespace Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Integrity.WholeImage.Snapshot file limits}

/-- The logical binding maps to the sole attached autoindex in this image.
For an admitted `b : Bound s`, `b.projected` and `b.index_binding` certify
the contents of this same `b.catalog.idx` assembly. -/
theorem Catalog.sole_index (k : Catalog s) : ∃ w, ParentKey.Backing k w :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey.sole_index k

/-- Also excludes replacing the UNIQUE pair with repeated terms without
changing the number of catalog objects. Extra objects fail `wrong_count`. -/
theorem wrong_parent_sql {sql : String}
    (present : some ("p", some sql) ∈ (s.forest.objects.map Prod.fst).map source?)
    (different : sql ≠ parentSQL) : inspect? s = none :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey.wrong_parent_sql present different

end Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage
