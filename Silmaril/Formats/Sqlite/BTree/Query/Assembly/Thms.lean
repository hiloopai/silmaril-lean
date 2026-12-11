module

public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Defs
import Silmaril.Proofs.Formats.Sqlite.BTree.Query.Assembly.Lookup

public section
namespace Silmaril.Formats.Sqlite.BTree.Query

open Wire.Tree

/-- On a fully decodable table, lookup and strict record decoding commute.
Even a repeated rowid would select the first record on both sides. -/
theorem tableEntries?_lookup {encoding : File.TextEncoding} {entries : List Entry}
    {rows : List (Int × List Value)} (h : tableEntries? encoding entries = some rows) (key : Int) :
    Abstract.lookupList key rows = (tablePayload? key entries).bind (storageRow? encoding) :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Query.Assembly.lookup_payload h key

theorem lookupList_eq_routed {tree : Silmaril.Semantics.BTree.Tree Int (List Value)}
    (valid : tree.Valid) (key : Int) :
    Abstract.lookupList key tree.entries = tree.lookup? key :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Query.Assembly.lookup_tree valid key

theorem RepresentsTable.lookup {encoding assembly tree}
    (h : RepresentsTable encoding assembly tree) (key : Int) :
    (tablePayload? key assembly.entries).bind (storageRow? encoding) = tree.lookup? key :=
  (tableEntries?_lookup h.2.2 key).symm.trans (lookupList_eq_routed h.2.1 key)

theorem readDatabase_of_assembly {files : Nat → Option Bytes} {slot root limits bytes image assembly rows}
    (file : files slot = some bytes) (parsed : File.parse? bytes = some image)
    (built : assembleImage image root limits = .ok assembly) (family : assembly.family = .table)
    (decoded : tableEntries? image.header.encoding assembly.entries = some rows) :
    readDatabase files limits slot root = some (ReadModel.ofList rows) := by
  simp [readDatabase, readTable?, file, parsed, built, Except.toOption, family, decoded]

/-- Every strictly increasing decoded sequence admits an abstract value.
The single abstract leaf imposes no physical page-size constraint. -/
theorem representsTable_exists {encoding : File.TextEncoding} {assembly : Assembly}
    {rows : List (Int × List Value)} (family : assembly.family = .table)
    (decoded : tableEntries? encoding assembly.entries = some rows)
    (ordered : rows.Pairwise (fun a b => a.1 < b.1)) :
    ∃ tree, RepresentsTable encoding assembly tree := by
  refine ⟨⟨0, rows⟩, family, ⟨ordered, ?_⟩, decoded⟩
  simp [Silmaril.Semantics.BTree.InRange]

/-- Interior and leaf index records retain their traversal slots. -/
theorem indexEntries?_slots {encoding : File.TextEncoding} {entries : List Wire.Tree.Entry}
    {records : List (List Value)} (h : indexEntries? encoding entries = some records) :
    records.length = entries.length ∧ ∀ (i : Nat) row, records[i]? = some row →
      ∃ bytes, entries[i]? = some (.indexRecord bytes) ∧ storageRow? encoding bytes = some row :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Query.Assembly.indexEntries?_slots h

end Silmaril.Formats.Sqlite.BTree.Query
