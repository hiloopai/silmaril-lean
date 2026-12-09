module

import Silmaril.Formats.Sqlite.File.PagePatch.Thms

namespace Silmaril.Formats.Sqlite.File.PagePatch

-- Synthetic geometry only. Two logical pages, each with one reserved byte,
-- and a third physical page beyond the logical end.
private def image : Image where
  source := Bytes.ofList [0,1,2,3,4,5,6,7,8,9,10,11]
  header := ⟨4, 1, 1, 1, 1, 2, 0, 0, 1, 4, 0, 0, .utf8, 0, false, 0, 1, 0⟩
  pageCount := 2
  physicalPageCount := 3

private def edit (number offset : Nat) (expected replacement : List UInt8) : Option Bytes :=
  apply? ⟨number, offset, .ofList expected, .ofList replacement⟩ image

example : edit 2 1 [5,6] [50,60] = some (.ofList [0,1,2,3,4,50,60,7,8,9,10,11]) := by decide
example : edit 0 0 [0] [1] = none := by decide
example : edit 3 0 [8] [1] = none := by decide
example : edit 1 2 [2,3] [1,1] = none := by decide
example : edit 1 2 [2,3,4] [1,1,1] = none := by decide
example : edit 2 0 [5] [1] = none := by decide
example : edit 2 0 [] [] = none := by decide
example : edit 2 0 [4] [1,2] = none := by decide
example : edit 2 0 [4,5] [1] = none := by decide

#print axioms apply?_isSome_iff
#print axioms apply?_effect

end Silmaril.Formats.Sqlite.File.PagePatch
