module

import Silmaril.Dwarf.Location.GnuClient.Thms
meta import Silmaril.Dwarf.Location.GnuClient.Defs

/-! # Single-CU traversal through same-PC location descriptions -/

namespace Silmaril.Dwarf.Location.GnuClient.Tests

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
private def word (i : Nat) := Wire.encode .little 4 i

private def abbr : List UInt8 :=
  [1, 0x11, 1, 0x11, 1, 0, 0, 2, 0x34, 0, 0xb7, 0x42, 0x17, 2, 0x17, 0, 0, 0]

-- Each variable covers only view 2 at CU low PC + 1.
private def payload : List UInt8 := [2, 3, 4, 1, 1, 1, 0x50, 0, 2, 3, 4, 1, 1, 1, 0x51, 0]

private def fixture (first second : Nat) (lists := payload) : Info.Sections :=
  let entry := fun v => [2] ++ word v ++ word (v + 2)
  let body := [5, 0, 1, 4] ++ word 0 ++ [1] ++ word 10 ++ entry first ++ entry second ++ [0]
  let table := [5, 0, 4, 0] ++ word 0 ++ lists
  fun k => match k with
    | .abbrev => some (bytes abbr)
    | .info => some (bytes (word body.length ++ body))
    | .loclists => some (bytes (word table.length ++ table))
    | _ => none

private def selected (src : Info.Sections) (pos view : Nat) : Option (List (List UInt8)) := do
  let idx ← (decode src 0).toOption
  let b ← idx.lookup pos
  return (b.locals.select ⟨11, view⟩).map Wire.Cursor.bytes

private def err (src : Info.Sections) : Option Error :=
  match decode src 0 with
  | .error e => some e
  | .ok _ => none

#guard selected (fixture 12 20) 26 2 == some [[0x51]]
#guard selected (fixture 20 12) 26 2 == some [[0x50]]
#guard err (fixture 12 12) == some .badStart

#guard selected (fixture 12 20) 17 3 == some []
#guard selected (fixture 12 20) 18 2 == none
#guard selected (fixture 12 20) 35 2 == none
#guard err (fixture 13 20) == some .badStart
#guard err (fixture 12 19) == some .badStart
#guard err (fixture 12 20 (payload ++ [0])) == some .trailingBytes
#guard err (fun k => if k == .loclists then none else fixture 12 20 payload k) == some .missingLists

private def twice (sectionId : Wire.Section) : Info.Sections := fun k =>
  (fixture 12 20 payload k).map (fun xs => if k == sectionId then xs ++ xs else xs)

#guard err (twice .info) == some .profile
#guard err (twice .loclists) == some .profile

-- A client with a second, independently justified layout gets exactly
-- the same DIE and local expressions as the section reader.
example {src : Info.Sections} {id pos : Nat} {idx alt : Index} {b : Binding}
    (read : decode src id = .ok idx) (hit : idx.lookup pos = some b)
    (layout : Complete src id alt) : alt.lookup pos = some b := by
  rw [← unique (complete read) layout, hit]

end Silmaril.Dwarf.Location.GnuClient.Tests
