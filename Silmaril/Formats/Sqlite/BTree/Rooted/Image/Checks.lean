module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Defs

namespace Silmaril.Formats.Sqlite.BTree.Rooted.Image.Checks

open Wire.Tree

def indexed : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/table-index.db"⟩
def spilled : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/spilled-index.db"⟩
def clustered : Bytes := ⟨include_bytes "../../../Integrity/WithoutRowid/PrimaryIndex/data/overflow.db"⟩

def replay? (bytes : Bytes) (root : Nat) : Option Bool := do
  let image ← File.parse? bytes
  let a ← (assembleImage image root).toOption
  return checkImage image root a

#guard replay? indexed 1 == some true
#guard replay? indexed 2 == some true
#guard replay? indexed 3 == some true
#guard replay? spilled 3 == some true
#guard replay? clustered 2 == some true

/-- Mutate the first content byte after a spill page's link. The original
annotations remain well linked but can no longer replay on the new image. -/
def stale? : Option Bool := do
  let image ← File.parse? spilled
  let a ← (assembleImage image 3).toOption
  let chain ← a.overflowClaims.head?
  let n ← chain.pages.head?
  let offset := (n - 1) * image.header.pageSize + 4
  let old ← spilled.data[offset]?
  let changed ← File.parse? ⟨spilled.data.set! offset (old ^^^ 1)⟩
  return decide (Layout 3 a) && !checkImage changed 3 a

#guard stale? == some true

end Silmaril.Formats.Sqlite.BTree.Rooted.Image.Checks
