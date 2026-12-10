module

import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.File.Reader.Defs
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.File.Reader.Defs

/-! Evaluation checks for the shared SQLite file reader seam on ordinary
SQLite 3.54.1 fixtures already pinned in the integrity suite. -/
namespace Silmaril.Formats.Sqlite.File.Reader.Checks

open Silmaril.Formats
open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.File.Reader

def freelistFixture : Bytes := ⟨include_bytes "../../Integrity/Integrated/data/freelist.db"⟩
def validFixture : Bytes := ⟨include_bytes "../../Integrity/Fixtures/data/valid.db"⟩

#guard btreeHeaderOffset 1 == 100
#guard btreeHeaderOffset 2 == 0

#guard match File.parse? validFixture with
  | some image => pageInBounds image 1 && !pageInBounds image (image.pageCount + 1)
  | none => false

#guard match File.parse? validFixture with
  | some image =>
      match readBtreeHeader image 1 with
      | .ok header => header.offset == 100 && header.kind == .tableLeaf
      | .error _ => false
  | none => false

#guard match File.parse? freelistFixture with
  | some image =>
      match PageClaims.freelist image with
      | .ok (freelist, claim) =>
          freelist.trunks == [6] && freelist.leaves == [4, 5] &&
            claim.trunks == [6] && claim.leaves == [4, 5]
      | .error _ => false
  | none => false

#guard match File.parse? freelistFixture with
  | some image =>
      match completeNonSchemaAccounting image [2, 3] with
      | .ok accounting => accounting.claims.pages == [6, 4, 5, 2, 3]
      | .error _ => false
  | none => false

#guard match File.parse? freelistFixture with
  | some image =>
      match completeNonSchemaAccounting image [2] with
      | .error (.unaccountedPages [3]) => true
      | _ => false
  | none => false

end Silmaril.Formats.Sqlite.File.Reader.Checks
