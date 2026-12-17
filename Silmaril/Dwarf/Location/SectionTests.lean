module

import Silmaril.Dwarf.Location.Thms
import Silmaril.Dwarf.Location.RangeLists.Tests
import Silmaril.Dwarf.Location.GnuViews.Tests
import Silmaril.Dwarf.Location.GnuClient.Tests
meta import Silmaril.Dwarf.Location.Defs

/-! # Executable regressions for bounded tables, opcode lowering and CFA expressions -/

namespace Silmaril.Dwarf.Location.Tests

example : decodeExpression { version := .v5, size := .double } [0x91, 0x78] =
    .ok (frameSlot (-8)) := by rfl

example : evalScalar 8 (fun _ => some 32) (fun _ => none) none [0x77, 8] = .ok 40 := by rfl

private def cur (bytes : List UInt8) : Wire.Cursor := Wire.Cursor.ofBytes ⟨bytes.toArray⟩

private def fieldBytes (width n : Nat) : List UInt8 := Wire.encode .little width n

private def table (fmt : Wire.Format) (payload : List UInt8) : Wire.Cursor :=
  let n := fmt.offsetSize
  let hdr := [5, 0, 1, 0, 1, 0, 0, 0] ++ fieldBytes n n
  let escape := if fmt == .dwarf64 then [255, 255, 255, 255] else []
  cur (escape ++ fieldBytes n (hdr.length + payload.length) ++ hdr ++ payload)

private def ctx : Context where
  version := .v5
  size := .byte
  typeAt := fun off => if off == 20 then some ⟨off, .byte, true⟩ else none

private def machine : Machine :=
  { size := .byte, pc := 10, cfa := some 28, reg := fun _ => some 3,
    mem := fun a => if a == 20 then some 42 else none, entryReg := fun _ => some 5 }

private def fault? {α : Type} : Except DecodeError α → Option DecodeError
  | .error e => some e
  | .ok _ => none

private def addresses : Wire.Cursor := cur [6, 0, 0, 0, 5, 0, 1, 0, 10, 20, 99]

-- The last byte belongs to a different contribution.
#guard ((readAddresses ctx ⟨.addr, 8⟩ addresses).toOption.map fun (c, rest) =>
  (c.addr 1, c.addr 2, rest.pos)) == some (some 20, none, 10)
#guard fault? (readAddresses ctx ⟨.addr, 9⟩ addresses) == some .badTable
#guard fault? (readAddresses ctx ⟨.addr, 8⟩ (cur [4, 0, 0, 0, 5, 0, 1, 1])) == some .segmented

example : SameScope [⟨4, 9⟩, ⟨2, 4⟩] [⟨2, 9⟩] := by
  apply (sameScope_iff ..).mp
  rfl

example : sameScope [⟨2, 4⟩, ⟨5, 9⟩] [⟨2, 9⟩] = false := by rfl

-- Exercise every standard RLE code in deliberately unsorted order.
private def rng : List UInt8 :=
  [1, 1, 4, 3, 4, 2, 0, 1, 3, 1, 2, 5, 30, 4, 0, 2, 6, 40, 45, 7, 50, 1, 0]

private def ranges (fmt : Wire.Format) (bytes : List UInt8) : Except DecodeError (List Span) := do
  let (cu, _) ← readAddresses ctx ⟨.addr, 8⟩ addresses
  decodeRanges cu (table fmt bytes) (.indexed ⟨.rnglists, fmt.lengthSize + 8⟩ 0) none

private def expected : List Span :=
  [⟨23, 24⟩, ⟨10, 20⟩, ⟨20, 22⟩, ⟨30, 32⟩, ⟨40, 45⟩, ⟨50, 51⟩]

#guard (ranges .dwarf32 rng).toOption == some expected
#guard (ranges .dwarf64 rng).toOption == some expected
#guard (ranges .dwarf32 [6, 9, 9, 0]).toOption == some []
#guard fault? (ranges .dwarf32 [6, 8, 9, 6, 7, 10, 0]) == some .overlappingRanges
#guard fault? (ranges .dwarf32 [7, 250, 6, 0]) == some .badRange
#guard fault? (ranges .dwarf32 [4, 0, 1, 0]) == some .missingBase
#guard fault? (ranges .dwarf32 [1, 2, 0]) == some (.noAddress 2)
#guard fault? (ranges .dwarf32 [6, 1, 2]) == some (.wire .truncated)
#guard fault? (ranges .dwarf32 [8]) == some (.unsupportedListOp 8)
#guard fault? (decodeRanges ctx (table .dwarf32 rng) (.indexed ⟨.rnglists, 12⟩ 1) none)
  == some .badIndex
#guard fault? (decodeRanges ctx (table .dwarf32 rng) (.direct ⟨.loclists, 16⟩) none)
  == some .wrongSection

-- All LLE codes. A bounded empty expression masks the default at PC 20.
private def loc : List UInt8 :=
  [1, 0, 4, 0, 1, 2, 0x91, 0x78, 2, 0, 1, 2, 0xa1, 1, 3, 1, 2, 0,
   6, 40, 4, 0, 2, 1, 0x50, 7, 42, 48, 1, 0x51, 8, 50, 1, 1, 0x52, 5, 1, 0x53, 0]

private def plan (bytes : List UInt8) : Except DecodeError Plan := do
  let (cu, _) ← readAddresses ctx ⟨.addr, 8⟩ addresses
  decodePlan cu none (.expr [0x9c]) (.list (table .dwarf32 bytes) (.direct ⟨.loclists, 16⟩))

private def matchesAt (pc value : Nat) : Option Bool := do
  let p ← (plan loc).toOption
  (p.check [⟨10, 60⟩] { machine with pc } 28 ⟨8, value, none⟩).toOption

#guard matchesAt 10 42 == some true
#guard matchesAt 20 3 == some false
#guard matchesAt 22 3 == some true
#guard matchesAt 60 3 == some false
#guard fault? (plan [5, 0, 6, 10, 0]) == some .misplacedDefault
#guard fault? (plan [5, 0, 5, 0, 0]) == some .duplicateDefault
#guard fault? (plan [7, 20, 10, 0, 0]) == some .badRange
#guard fault? (plan [7, 20, 21, 2, 0x91]) == some (.wire .truncated)

private def old : Context := { ctx with version := .v4 }

#guard (decodeRanges old (cur [255, 10, 0, 5, 0, 0]) (.direct ⟨.ranges, 0⟩) none).toOption
  == some [⟨10, 15⟩]
#guard fault? (decodeLocations old (cur [1, 2, 0, 1, 0, 0]) (.direct ⟨.loc, 0⟩) (some 0))
  == some (.wire .truncated)
#guard fault? (decodeExpression old [0xa3, 1, 0x50, 0x9f]) == some .wrongVersion
#guard fault? (decodeExpression ctx [0xff]) == some (.unsupportedOp 0xff)
#guard fault? (decodeExpression ctx [0x22]) == some .badStack
#guard fault? (decodeExpression ctx [0x50, 0x9f]) == some .badDescription
#guard fault? (decodeExpression ctx [0x50, 0x93, 1, 0x51]) == some .badDescription
#guard fault? (decodeExpression ctx [0xa3, 2, 0x50, 0x51]) == some .unsupportedEntry
#guard fault? (decodeExpression ctx [0xa4, 20, 2, 0, 0]) == some .badWidth
#guard fault? (decodeExpression ctx [0xa5, 0, 20, 0x30, 0x22]) == some .badStack

private def value (bs : List UInt8) : Option Nat := do
  let d ← (decodeExpression ctx bs).toOption
  assemble (← (d.read machine none 8).toOption)

#guard value [0x50, 0x9d, 4, 0, 0x9e, 1, 0xa5, 0x9d, 4, 4] == some 0xa3
#guard value [0xa3, 1, 0x50, 0x9f] == some 5
#guard value [0xa4, 20, 1, 0xff, 0xa8, 0, 0x9f] == some 255
#guard value [0xa5, 3, 20, 0xa9, 0, 0x9f] == some 3
#guard value [0x44, 0xa6, 1, 20, 0x9f] == some 42
#guard value [0x30, 0x9f] == some 0
#guard value [] == none

private def scalar := evalScalar 8 (fun r => some (if r == 7 then 32 else 15))
  (fun a => if a == 40 then some 16 else none)

#guard (scalar (some 32) [0x23, 8, 0x06]).toOption == some 16
#guard (scalar none [0x23, 8, 0x06]).toOption == none
#guard (scalar none [0x77, 8, 0x80, 0, 0x3f, 0x1a, 0x3b, 0x2a, 0x33, 0x24, 0x22]).toOption
  == some 48
#guard (scalar (some 32) [0x06, 0x13, 0x30]).toOption == none
#guard (scalar (some 32) [0x94, 1]).toOption == none
#guard (scalar none [0x50]).toOption == none
#guard (scalar (some 32) []).toOption == none

-- Packed lists can contain opaque, unsupported expressions before the target.
-- Every interior offset, even an embedded zero, must fail.
private def packed (fmt : Wire.Format) (delta : Nat) : Except DecodeError Locations := do
  let (cu, _) ← readAddresses ctx ⟨.addr, 8⟩ addresses
  let payload := [1, 77, 5, 2, 0, 255, 0] ++ loc
  let pos := fmt.lengthSize + 8 + fmt.offsetSize + delta
  ByteLists.decode cu (table fmt payload) (.direct ⟨.loclists, pos⟩) none

#guard (List.range 6).all fun i => fault? (packed .dwarf32 (i + 1)) == some .badIndex
#guard fault? (packed .dwarf32 0) == some (.noAddress 77)
#guard ([.dwarf32, .dwarf64] : List Wire.Format).all fun fmt =>
  ((packed fmt 7).toOption.map fun ls =>
    (verifyAtPC [⟨10, 60⟩] ls machine (some 28) ⟨8, 42, none⟩).toOption) == some (some true)

private def indexedLoc (delta : Nat) (payload : List UInt8) : Except DecodeError Locations :=
  let src := cur (fieldBytes 4 (12 + payload.length) ++ [5, 0, 1, 0, 1, 0, 0, 0] ++
    fieldBytes 4 delta ++ payload)
  ByteLists.decode ctx src (.indexed ⟨.loclists, 12⟩ 0) none

#guard fault? (indexedLoc 6 [5, 1, 0, 0]) == some .badIndex
#guard (indexedLoc 8 [5, 1, 0, 0, 0]).toOption.isSome
#guard fault? (indexedLoc 4 [9]) == some (.unsupportedListOp 9)
#guard fault? (indexedLoc 4 [5, 1, 0x51]) == some (.wire .truncated)
#guard fault? (indexedLoc 4 [5, 0, 5, 0, 0]) == some .duplicateDefault
#guard fault? (indexedLoc 4 [5, 0, 6, 9, 0]) == some .misplacedDefault
#guard fault? (indexedLoc 4 [8, 255, 1, 0, 0]) == some .badRange

private def legacyPacked (pos : Nat) : Except DecodeError Locations :=
  ByteLists.decode old (cur [1, 2, 2, 0, 0, 0, 0, 0, 255, 10, 0, 5, 1, 0, 0x50, 0, 0])
    (.direct ⟨.loc, pos⟩) none

#guard (List.range 7).all fun i => fault? (legacyPacked (i + 1)) == some .badIndex
#guard ((legacyPacked 8).toOption.map fun ls => ls.entries.map Binding.range) == some [⟨10, 15⟩]

example : ByteLists.Encoded .v5 .byte (cur [0]) ⟨[], none⟩
    ⟨(cur [0]).data, 1, 1, by decide⟩ := by
  apply (ByteLists.readList_iff ..).mp
  rfl

end Silmaril.Dwarf.Location.Tests
