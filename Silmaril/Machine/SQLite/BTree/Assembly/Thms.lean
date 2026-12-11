module

public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Thms
public import Silmaril.Machine.SQLite.VirtualMachine.Thms

public section
namespace Silmaril.Machine.SQLite.BTree

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree.Query Silmaril.Formats.Sqlite.BTree.Wire.Tree
open VirtualMachine

/-- A point read from a file slot and root, including misses and the VM's
NULL default. This result requires successful decoding of the entire table. -/
theorem pointProgram_payload {files : Nat → Option Bytes} {slot root limits bytes image assembly rows}
    (file : files slot = some bytes) (parsed : File.parse? bytes = some image)
    (built : assembleImage image root limits = .ok assembly) (family : assembly.family = .table)
    (decoded : tableEntries? image.header.encoding assembly.entries = some rows)
    (column : Nat) (key : Int64) :
    pointResult (observe (run (readDatabase files limits) (pointProgram slot root column key) 6 initial)) =
      .ok (((tablePayload? key.toInt assembly.entries).bind (storageRow? image.header.encoding)).map
        fun row => row[column]?.getD .null) := by
  rw [pointProgram_lookup (readDatabase_of_assembly file parsed built family decoded),
    ← tableEntries?_lookup decoded]
  rfl

/-- The same read agrees with routed abstract lookup for any valid tree
representing the signed rowids and complete stored rows in traversal order. -/
theorem pointProgram_tree {files : Nat → Option Bytes} {slot root limits bytes image assembly tree}
    (file : files slot = some bytes) (parsed : File.parse? bytes = some image)
    (built : assembleImage image root limits = .ok assembly)
    (rep : RepresentsTable image.header.encoding assembly tree) (column : Nat) (key : Int64) :
    pointResult (observe (run (readDatabase files limits) (pointProgram slot root column key) 6 initial)) =
      .ok ((tree.lookup? key.toInt).map fun row => row[column]?.getD .null) := by
  rw [pointProgram_payload file parsed built rep.1 rep.2.2, rep.lookup]

end Silmaril.Machine.SQLite.BTree
