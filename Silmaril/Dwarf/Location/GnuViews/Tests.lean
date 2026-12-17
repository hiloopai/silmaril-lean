module

import Silmaril.Dwarf.Location.GnuViews.Thms
meta import Silmaril.Dwarf.Location.GnuViews.Defs

/-! # Separate view streams, shared PCs, simultaneous copies and failure cases -/

namespace Silmaril.Dwarf.Location.GnuViews.Tests

private def cur (bs : List UInt8) : Wire.Cursor := .ofBytes ⟨bs.toArray⟩
private def ctx : Context := { version := .v5, size := .byte }

private def problem {α : Type} : Except Error α → Option Error
  | .error e => some e
  | .ok _ => none

private def one : ByteLists.Blocks := [(⟨10, 10⟩, cur [0x50])]

example : Binds (cur [2, 3]) one [⟨⟨10, 2⟩, ⟨10, 3⟩, cur [0x50]⟩] := by
  apply (readPairs_iff ..).mp
  rfl

#guard problem (readPairs (cur [3, 2]) one) == some .reversed
#guard problem (readPairs (cur [1, 0x80]) one) == some (.wire .truncated)
#guard problem (readPairs (cur [2, 3, 4]) one) == some .extraViews
#guard (readPairs (cur [0x80, 1, 0x81, 1]) one).toOption.map
  (fun rs => rs.map fun r => (r.first.view, r.stop.view)) == some [(128, 129)]
#guard (readPairs (cur (List.replicate 10 0xff ++ [1, 0])) one).toOption.isNone

private def header (payload : List UInt8) : Wire.Cursor :=
  cur (Wire.encode .little 4 (8 + payload.length) ++ [5, 0, 1, 0, 0, 0, 0, 0] ++ payload)

-- Empty ordinary list, earlier paired list, then three pairs and a
-- base change. An empty expression masks the default at (10, 2).
private def previous : List UInt8 := [0, 1, 2, 7, 8, 8, 1, 0x52, 0]
private def pairs : List UInt8 := [2, 3, 3, 2, 0, 0]
private def entries : List UInt8 :=
  [6, 10, 4, 0, 0, 0, 4, 0, 2, 1, 0x50, 7, 11, 12, 1, 0x51, 5, 1, 0x52, 0]

private def input : Input :=
  { ctx, format := .dwarf32, src := header (previous ++ pairs ++ entries),
    views := ⟨.loclists, 21⟩, locations := ⟨.loclists, 27⟩, prior := [.ordinary, .paired 15] }

private def expressions (pc view : Nat) : Option (List (List UInt8)) := do
  let (ls, _) ← (decode input).toOption
  return (ls.select ⟨pc, view⟩).map Wire.Cursor.bytes

#guard expressions 10 1 == some [[0x52]]
#guard expressions 10 2 == some [[]]
#guard expressions 10 3 == some [[0x50]]
#guard expressions 11 7 == some [[0x50], [0x51]]
#guard expressions 12 1 == some [[0x50]]
#guard expressions 12 2 == some [[0x52]]
#guard problem (decode { input with prior := [] }) == some .badStart
#guard problem (decode { input with views := ⟨.loclists, 22⟩ }) == some .badStart
#guard problem (decode { input with locations := input.views }) == some .badStart
#guard problem (decode { input with views := ⟨.loc, 21⟩ }) == some (.decode .wrongSection)
#guard problem (decode { input with format := .dwarf64 }) == some (.decode .badWidth)
#guard problem (decode { input with ctx := { ctx with version := .v4 } }) == some (.decode .wrongVersion)
#guard problem (packet ctx none (cur [0, 0, 9, 0]) 2) == some (.decode (.unsupportedListOp 9))
#guard problem (packet ctx none (cur [0, 0, 6, 12, 0]) 2) == some .extraViews
#guard problem (packet ctx none (cur [0, 7, 5, 6, 0, 0]) 1) == some (.wire .truncated)
#guard problem (packet ctx none (cur [0, 0, 7, 5, 6, 0]) 2) == some (.decode (.wire .truncated))

private def observation (context : Option Point) (copy : Nat) : Except Error Bool := do
  let (ls, _) ← decode input
  let m : Machine :=
    { pc := 11, size := .byte, reg := fun r => some (if r = 1 then copy else 6), mem := fun _ => none }
  ls.check context (.single (.whole (.register 0))) [⟨10, 14⟩] m 6 5 ⟨8, 6, none⟩

#guard problem (observation none 6) == some .missingView
#guard problem (observation (some ⟨10, 3⟩) 6) == some .wrongPC
#guard problem (observation (some ⟨11, 2 ^ 64⟩) 6) == some .largeView
#guard (observation (some ⟨11, 3⟩) 6).toOption == some true
#guard (observation (some ⟨11, 3⟩) 7).toOption == some false

end Silmaril.Dwarf.Location.GnuViews.Tests
