module

import Silmaril.Data.IncludeBytes
import Silmaril.Machine.SQLite.BTree.Assembly.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Defs
meta import Silmaril.Machine.SQLite.VirtualMachine.Defs

namespace Silmaril.Machine.SQLite.BTree.Assembly.Checks

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree.Query Silmaril.Formats.Sqlite.BTree.Wire.Tree
open VirtualMachine

def indexed : Bytes := ⟨include_bytes "../../../../Formats/Sqlite/Integrity/Interior/data/table-index.db"⟩
def spilled : Bytes := ⟨include_bytes "../../../../Formats/Sqlite/BTree/Rowid/data/rowid-signed-overflow.db"⟩

def snapshots : Vdbe.Database := readDatabase
  (fun slot => if slot == 0 then some indexed else if slot == 1 then some spilled else none) {}

def point (slot column : Nat) (key : Int64) :=
  pointResult (observe (run snapshots (pointProgram slot 2 column key) 6 initial))

#guard (snapshots 0 2).map (·.entries.length) == some 400
#guard (snapshots 0 3).isNone
#guard (snapshots 2 2).isNone
#guard point 0 1 1 = .ok (some (.integer 856))
#guard point 0 1 401 = .ok none
#guard point 0 2 1 = .ok (some .null)
-- The INTEGER PRIMARY KEY alias is stored as NULL.
#guard point 0 0 1 = .ok (some .null)
#guard point 1 0 (-80) = .ok (some (.text "small--080"))
#guard point 1 0 300 = .ok (some (.text ("overflow:" ++ String.join (List.replicate 140 "0123456789"))))

def indexRows? := (assembleBytes indexed 3).toOption.bind
  (fun a => indexEntries? .utf8 a.entries)

#guard indexRows?.map List.length == some 400
#guard indexRows?.bind List.head? = some [.integer 1, .integer 244]

def rootEntries? (root : Nat) : Option (List Entry) := do
  let assembly ← (assembleBytes indexed root).toOption
  let page ← assembly.tree.pagesEvidence.head?
  pageEntries? page

#guard ((rootEntries? 2).bind (tableEntries? .utf8)).map List.length == some 0
#guard ((rootEntries? 3).bind (indexEntries? .utf8)).map List.length == some 7
#guard (indexEntries? .utf8 [.tableSeparator 4]).isNone
#guard (tableEntries? .utf8 [.indexRecord [1]]).isNone
#guard (tableEntries? .utf8 [.tableRow 1 [2, 8], .tableRow 2 [2, 15, 255]]).isNone

end Silmaril.Machine.SQLite.BTree.Assembly.Checks
