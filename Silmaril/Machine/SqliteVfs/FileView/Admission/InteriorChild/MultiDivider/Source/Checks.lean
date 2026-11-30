module

import Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider.Source.Thms
meta import Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider.Defs
meta import Silmaril.Formats.Sqlite.File.Defs
meta import Silmaril.Formats.Sqlite.Varint.Defs

namespace Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider

open Silmaril.Formats.Sqlite

private def readFields (view : File.View) (base : Nat) : Option (List (Int × Nat × Nat × Nat) × Nat) := do
  let page ← Interior.read? view base
  guard (view.be? (base + 3) 2 == some page.dividers.length)
  guard (view.be? (base + 8) 4 == some page.rightmost)
  let cells ← page.dividers.zipIdx.mapM fun (cell, index) => do
    guard (view.be? (base + 12 + 2 * index) 2 == some cell.start)
    guard (view.be? cell.start 4 == some cell.leftChild)
    let (key, stop) ← Varint.read? view (cell.start + 4)
    guard (stop == cell.stop && File.signed 8 key.toNat == cell.upperKey)
    pure (cell.upperKey, cell.leftChild, cell.start, cell.stop)
  pure (cells, page.rightmost)

private def synthetic (base : Nat) (reversed : Bool) : File.View :=
  let header : Array UInt8 := #[5, 0, 0, 0, 2, 1, 238, 0, 0, 0, 0, 9]
  let pointers : Array UInt8 := if reversed then #[1, 238, 1, 243] else #[1, 243, 1, 238]
  let first := #[0, 0, 0, 3] ++ Array.replicate 9 (255 : UInt8)
  let second : Array UInt8 := #[0, 0, 0, 4, 7]
  File.View.ofBytes ⟨⟨Array.replicate base 0 ++ header ++ pointers ++
    Array.replicate (494 - (base + 16)) 0 ++ second ++ first⟩⟩

private def zeroCell (base : Nat) : File.View :=
  let header : Array UInt8 := #[5, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 9]
  File.View.ofBytes ⟨⟨Array.replicate base 0 ++ header ++ Array.replicate (500 - base) 0⟩⟩

private def partialPointer : File.View :=
  let header : Array UInt8 := #[5, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 9]
  File.View.ofBytes ⟨⟨Array.replicate 499 0 ++ header ++ #[1]⟩⟩

private def lastCell (start : Nat) (last : UInt8) : File.View :=
  let header : Array UInt8 := #[5, 0, 0, 0, 1, 1, UInt8.ofNat start, 0, 0, 0, 0, 9]
  let pointer : Array UInt8 := #[1, UInt8.ofNat start]
  let cell : Array UInt8 := if start == 507 then #[0, 0, 0, 3, last] else #[0, 0, last]
  File.View.ofBytes ⟨⟨header ++ pointer ++ Array.replicate (start - 14) 0 ++ cell⟩⟩

private def expected : List (Int × Nat × Nat × Nat) := [(-1, 3, 499, 512), (7, 4, 494, 499)]

#guard readFields (synthetic 0 false) 0 == some (expected, 9)
#guard readFields (synthetic 100 false) 100 == some (expected, 9)
#guard (Interior.read? (synthetic 0 true) 0).isNone
#guard (Interior.read? (synthetic 100 true) 100).isNone
#guard (Interior.read? (zeroCell 0) 0).isNone
#guard (Interior.read? (zeroCell 100) 100).isNone
#guard (partialPointer.be? 511 2).isNone && (Interior.read? partialPointer 499).isNone
#guard ((lastCell 509 3).be? 509 4).isNone && (Interior.read? (lastCell 509 3) 0).isNone
#guard (Varint.read? (lastCell 507 128) 511).isNone && (Interior.read? (lastCell 507 128) 0).isNone
#guard readFields (lastCell 507 7) 0 == some ([(7, 3, 507, 512)], 9)

#print axioms decoded_pointer_sources

end Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider
