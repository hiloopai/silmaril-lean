module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Query.Index.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Defs
meta import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report

namespace Silmaril.Formats.Sqlite.BTree.Query.Index.Checks

open Integrity.WholeImage

-- The absent branch is never used by a successful projection.
def cmp (x y : Option Integrity.Key) : Ordering :=
  compareOfLessAndEq (x.getD []) (y.getD [])

example (x y : Integrity.Key) (lt : x < y) : cmp (some x) (some y) = .lt := by
  simp [cmp, compareOfLessAndEq, lt]

def indexed : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/table-index.db"⟩
def spec : Integrity.IndexDef := ⟨"tv", "t", [1], false⟩

def agrees? : Option Bool := do
  let a ← (Wire.Tree.assembleBytes indexed 3).toOption
  let checked ← indexData? a spec
  let rows ← indexEntries? .utf8 a.entries
  return rows.length == 400 && decide (rows.map Integrity.entryOf = checked.entries.map some)

#guard agrees? == some true
-- NULL is permitted in the indexed column but rejected in the rowid slot.
#guard (indexKey? spec (.indexRecord [3, 0, 9])).isSome
#guard (indexKey? spec (.indexRecord [3, 9, 0])).isNone
#guard (indexKey? spec (.indexRecord [2, 9])).isNone
#guard (indexKey? spec (.indexRecord [3, 13, 9])).isNone

end Silmaril.Formats.Sqlite.BTree.Query.Index.Checks
