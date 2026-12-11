module

public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Thms
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
import Silmaril.Proofs.Formats.Sqlite.BTree.Query.Index.Projection

public section
namespace Silmaril.Formats.Sqlite.BTree.Query

open Integrity (Key IndexDef entryOf)

/-- The existing ascending integer/NULL index check supplies the complete
records and their ordered keys, including a final non-NULL locator. The
comparator needs to preserve lexicographic order only on present keys.
Owner correspondence and schema binding remain separate. -/
theorem representsIndex_of_indexData {a : Wire.Tree.Assembly} {idx : IndexDef}
    {data : Integrity.Report.IndexData} (read : Integrity.WholeImage.indexData? a idx = some data)
    (cmp : Option Key → Option Key → Ordering)
    (ordered : ∀ x y : Key, x < y → cmp (some x) (some y) = .lt) :
    ∃ records, RepresentsIndex .utf8 a entryOf cmp records ∧
      records.map entryOf = data.entries.map some ∧
      ∀ k ∈ data.entries, k.length = idx.columns.length + 1 ∧ k.getLast? ≠ some ⊥ :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Query.Index.represents read cmp ordered

end Silmaril.Formats.Sqlite.BTree.Query
