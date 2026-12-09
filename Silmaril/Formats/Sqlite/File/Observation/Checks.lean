module

import Silmaril.Formats.Sqlite.File.Thms
import Silmaril.Formats.Sqlite.File.Write.Thms
import Silmaril.Semantics.SQLite.Relational.Observation.Thms

/-!
# Logical and physical page counts

The writer's header declares two 512-byte pages with matching validity
counters. The image parser accepts a trailing whole page. These fixtures
exercise header and size checks only, without interpreting the page bodies.
-/

namespace Silmaril.Formats.Sqlite.File.Observation

open Silmaril.SQLite.Relational (Ext)
open Silmaril.Relational (QueryRel)

private inductive Query where
  | pageSize
  | pageCount

private def sizeOnly (q : Query) := q = .pageSize

private def model (count : Image → Nat) : Ext (Ext.Admitted parse?) Query Nat :=
  Ext.reindex (Ext.parsed parse?) id (QueryRel.ofTotal fun image q =>
    match q with
    | .pageSize => image.header.pageSize
    | .pageCount => count image)

private def logical := model Image.pageCount
private def physical := model Image.physicalPageCount

-- Both models agree for every admitted file on the restricted query language.
example : Ext.restrictTo (fun _ => True) sizeOnly logical =
    Ext.restrictTo (fun _ => True) sizeOnly physical := by
  funext _ q
  rcases q with ⟨_, rfl⟩
  rfl

private def fixture (pages : Nat) : Bytes :=
  (Bytes.ofList Write.header).append ⟨⟨Array.replicate (pages * 512 - 100) 0⟩⟩

example : parse? (Bytes.ofList [83]) = none := rfl

private def exactSize : Ext.Admitted parse? := ⟨fixture 2, by decide +kernel⟩
private def extraPage : Ext.Admitted parse? := ⟨fixture 3, by decide +kernel⟩

private theorem logicalTwo : (Ext.parsed parse? extraPage).pageCount = 2 := by decide +kernel
private theorem physicalTwo : (Ext.parsed parse? exactSize).physicalPageCount = 2 := by decide +kernel
private theorem physicalThree : (Ext.parsed parse? extraPage).physicalPageCount = 3 := by decide +kernel

private theorem extraPage_ne_two : ¬ physical extraPage .pageCount 2 :=
  fun h => (by decide : (3 : Nat) ≠ 2) (physicalThree.symm.trans h)

example : ¬ QueryRel.AgreesOn (fun _ _ => True) logical physical :=
  fun h => extraPage_ne_two ((h (db := extraPage) (query := .pageCount) trivial 2).mp logicalTwo)

private theorem sameSize : (Ext.parsed parse? exactSize).header.pageSize =
    (Ext.parsed parse? extraPage).header.pageSize := by decide +kernel

example : physical.FileEquiv sizeOnly exactSize extraPage := by
  rintro _ rfl r
  exact Iff.of_eq (congrArg (· = r) sameSize)

example : physical.Distinguishable (fun _ => True) exactSize extraPage :=
  ⟨.pageCount, trivial, 2, fun h => extraPage_ne_two (h.mp physicalTwo)⟩

-- Parsing only the header loses the trailing page. The full Image retains
-- its source, so this counterexample is specific to the header representation.
private def shortInput : Ext.Admitted parseHeader? := ⟨fixture 2, by decide +kernel⟩
private def longInput : Ext.Admitted parseHeader? := ⟨fixture 3, by decide +kernel⟩

private theorem sameHeader :
    Ext.parsed parseHeader? shortInput = Ext.parsed parseHeader? longInput := by decide +kernel

example : ¬ Function.Injective (Ext.parsed parseHeader?) := by
  intro inj
  have diff : shortInput.val.length ≠ longInput.val.length := by decide +kernel
  exact diff (congrArg (fun x => x.val.length) (inj sameHeader))

end Silmaril.Formats.Sqlite.File.Observation
