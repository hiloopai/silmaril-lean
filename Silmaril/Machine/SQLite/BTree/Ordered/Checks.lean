module

import Silmaril.Data.IncludeBytes
import Silmaril.Machine.SQLite.BTree.Ordered.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Defs
meta import Silmaril.Formats.Sqlite.Integrity.WholeImage.Defs

namespace Silmaril.Machine.SQLite.BTree.Ordered.Checks

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree.Query Integrity.WholeImage

def indexed : Bytes := ⟨include_bytes "../../../../Formats/Sqlite/Integrity/Interior/data/table-index.db"⟩

def agrees? : Option Bool := do
  let snapshot ← (read indexed).toOption
  let (_, t) ← snapshot.forest.objects.find? (fun obj => obj.2.assembly.root == 2)
  let cells ← tableCells? t.assembly
  let rows ← cells.mapM (fun c => c.rowid.map (fun id => (id.toInt, c.record)))
  let table ← readDatabase (fun _ => some indexed) {} 0 2
  return rows.length == 400 && decide (rows = table.entries)

#guard agrees? == some true
#guard rowidOrder [.tableRow (-1) [1], .tableSeparator (-1), .tableRow 0 [1]]
#guard !rowidOrder [.tableRow (-1) [1], .tableSeparator 0, .tableRow 0 [1]]
#guard !rowidOrder [.tableRow 2 [1], .tableRow 2 [1]]
#guard rowidOrder [.tableRow 9223372036854775807 [1]]
#guard rowidOrder []

end Silmaril.Machine.SQLite.BTree.Ordered.Checks
