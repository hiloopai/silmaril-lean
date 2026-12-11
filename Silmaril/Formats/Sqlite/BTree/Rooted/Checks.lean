module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Rooted.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.BTree.Rooted.Defs

namespace Silmaril.Formats.Sqlite.BTree.Rooted.Checks

open Wire.Tree

def indexed : Bytes := ⟨include_bytes "../../Integrity/Interior/data/table-index.db"⟩
def spilled : Bytes := ⟨include_bytes "../../Integrity/Interior/data/spilled-index.db"⟩
def clustered : Bytes := ⟨include_bytes "../../Integrity/WithoutRowid/PrimaryIndex/data/overflow.db"⟩

def checked (file : Bytes) (root : Nat) : Bool :=
  (assembleBytes file root).toOption.any fun a => decide (Layout root a)

#guard checked indexed 2
#guard checked indexed 3
#guard checked spilled 3
#guard checked clustered 2

def rejectsReversal : Bool :=
  (assembleBytes indexed 2).toOption.any fun a =>
    match a.tree with
    | .leaf _ => false
    | .node p children => !linksOk (.node p children.reverse)

#guard rejectsReversal
#guard (assembleBytes spilled 3).toOption.any fun a =>
  decide (a.tree.pages.length < (footprint a.tree).length) &&
  !decide (Layout 3 { a with overflowClaims := [] }) &&
  !decide (Layout 2 a)

end Silmaril.Formats.Sqlite.BTree.Rooted.Checks
