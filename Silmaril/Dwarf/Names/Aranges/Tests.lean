module

import Silmaril.Dwarf.Names.Aranges.Thms
meta import Silmaril.Dwarf.Names.Aranges.Defs

open Silmaril.Dwarf Silmaril.Dwarf.Wire Silmaril.Dwarf.Names.Aranges

private def frame (e : Endian) (f : Format) (body : List UInt8) : List UInt8 :=
  lengthBytes e f body.length ++ body

private def src (bs : List UInt8) : Cursor := Cursor.ofBytes ⟨bs.toArray⟩

-- The set starts at offset one. The first triple is at relative offset 15 or 25.
private def segmented (e : Endian) (f : Format) : Bool :=
  let pad : List UInt8 := if f == .dwarf32 then [9, 8, 7] else [9]
  let body := encode e 2 2 ++ encode e f.offsetSize 1234 ++ [2, 1] ++ pad ++
    [0] ++ encode e 2 65535 ++ encode e 2 1 ++
    [1] ++ encode e 2 65532 ++ encode e 2 4 ++ [0, 0, 0, 0, 0]
  let bs := frame e f body
  match take 1 (src ([42] ++ bs ++ [11])) with
  | .error _ => false
  | .ok (_, c) =>
    match (read e).run c with
    | .error _ => false
    | .ok (t, rest) =>
      t.header == ⟨f, 1234, 2, 1⟩ && t.size == bs.length && rest.bytes == [11] &&
      t.lookup (some 0) 65535 == [⟨0, 65535, 1⟩] &&
      t.lookup (some 1) 65535 == [⟨1, 65532, 4⟩] &&
      t.lookup none 65535 == [] && t.lookup (some 1) 65536 == []

#guard segmented .little .dwarf32
#guard segmented .big .dwarf32
#guard segmented .little .dwarf64
#guard segmented .big .dwarf64

private def flat (tail : List UInt8) (width : UInt8 := 1) (version : UInt8 := 2) : Cursor :=
  src (frame .little .dwarf32 ([version, 0, 0, 0, 0, 0, width, 0] ++ tail) ++ [0, 0])

private def accepts (tail : List UInt8) (width : UInt8 := 1) (version : UInt8 := 2) :=
  ((read .little).run (flat tail width version)).isOk

#guard accepts [0, 0]
#guard accepts [0, 1, 0, 0]
#guard accepts [255, 1, 0, 0]
#guard !(accepts [255, 2, 0, 0])
#guard !(accepts [1, 0, 0, 0])
#guard !(accepts [1, 2])  -- cannot borrow the suffix as a terminator
#guard !(accepts [1, 2, 0])
#guard !(accepts [0, 0, 0])
#guard !(accepts [0, 0] 0)
#guard !(accepts [0, 0] 1 5)
#guard !((read .little).run (src [0xf0, 0xff, 0xff, 0xff])).isOk
#guard !((read .little).run (src (frame .little .dwarf32
  [2, 0, 0, 0, 0, 0, 1, 1, 7, 0, 0, 0, 0, 0]))).isOk

private def cu : Info.DebugUnit :=
  ⟨⟨⟨7, .info, 0⟩, .v5, .dwarf32, 1, 0, .compile, 13⟩, ⟨12, 13, none, 1, 0x11, false, []⟩, []⟩
private def want : Inventory := ⟨cu.header.id, 0, [⟨0, 0, 1⟩]⟩
private def checked (ws : Inventory) (us := [cu]) :=
  readChecked .little (flat [0, 1, 0, 0]) .standard { units := us } 7 ws

#guard (checked want).isOk
#guard !(checked { want with owner := ⟨8, .info, 0⟩ }).isOk
#guard !(checked { want with items := [] }).isOk
#guard !(checked { want with segmentSize := 1 }).isOk
#guard !(checked want [cu, cu]).isOk
#guard !(checked want [{ cu with header := { cu.header with addressSize := 2 } }]).isOk

private def overlaps : Table := ⟨⟨.dwarf32, 0, 1, 0⟩, [⟨0, 2, 3⟩, ⟨0, 4, 7⟩]⟩
example : overlaps.lookup none 4 = overlaps.items := by decide +kernel
example : overlaps.lookup none 5 = [⟨0, 4, 7⟩] := by decide +kernel
example : overlaps.lookup (some 0) 4 = [] := by decide +kernel

private def twice (count : Nat) (ws : List Inventory) :=
  let one := frame .little .dwarf32 [2, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]
  checkSection .little .standard { units := [cu] } 7 (src (List.replicate count one).flatten) ws

#guard (twice 0 []).isOk
#guard (twice 2 [want, want]).isOk
#guard !(twice 2 [want]).isOk
#guard !(twice 1 [want, want]).isOk
#guard !(twice 1 []).isOk

private def second : Table := { overlaps with header := { overlaps.header with unit := 50 } }
example : candidates 7 [overlaps, second] none 4 = [⟨7, .info, 0⟩, ⟨7, .info, 50⟩] := by
  decide +kernel
