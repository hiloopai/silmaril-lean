module

public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Thms
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs
import Silmaril.Proofs.Formats.Sqlite.BTree.Query.Ordered.Rows

public section
namespace Silmaril.Formats.Sqlite.BTree.Query

/-- A rowid may equal the following separator. Dropping separators
still leaves strictly increasing rowids across the entire traversal. -/
theorem tableEntries?_ordered {encoding : File.TextEncoding} {entries : List Wire.Tree.Entry}
    {rows : List (Int × List Value)} (order : Integrity.WholeImage.rowidOrder entries = true)
    (decoded : tableEntries? encoding entries = some rows) :
    rows.Pairwise (fun a b => a.1 < b.1) :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Query.Ordered.strict order decoded

/-- Reuse the UTF-8 integrity cells. Every cell has a rowid and contributes
exactly its stored record to the query model, in the same position. -/
theorem tableEntries?_of_cells {a : Wire.Tree.Assembly} {cs : List Integrity.Cell}
    (h : Integrity.WholeImage.tableCells? a = some cs) :
    a.family = .table ∧ ∃ rows, tableEntries? .utf8 a.entries = some rows ∧
      cs.mapM (fun c => c.rowid.map (fun id => (id.toInt, c.record))) = some rows :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Query.Ordered.cells h

theorem representsTable_of_readTree {image limits} (t : Integrity.WholeImage.ReadTree image limits)
    (utf8 : image.header.encoding = .utf8) {cs : List Integrity.Cell}
    (h : Integrity.WholeImage.tableCells? t.assembly = some cs) :
    ∃ tree, RepresentsTable image.header.encoding t.assembly tree ∧
      cs.mapM (fun c => c.rowid.map (fun id => (id.toInt, c.record))) = some tree.entries :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Query.Ordered.represents t utf8 h

end Silmaril.Formats.Sqlite.BTree.Query
