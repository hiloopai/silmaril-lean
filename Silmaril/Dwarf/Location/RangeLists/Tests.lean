module

import Silmaril.Dwarf.Location.RangeLists.Thms
meta import Silmaril.Dwarf.Location.RangeLists.Defs

/-! # Nonpacked list starts, CU base changes and independent observations -/

namespace Silmaril.Dwarf.Location.RangeLists.Tests

private def cur (bs : List UInt8) : Wire.Cursor := .ofBytes ⟨bs.toArray⟩

private def ctx : Context :=
  { size := .byte, version := .v5, addr := fun i => [10, 20][i]? }

private def old : Context := { ctx with version := .v4 }

private def table (fmt : Wire.Format) (offsets : List Nat) (payload : List UInt8) : List UInt8 :=
  let n := fmt.offsetSize
  let os := offsets.flatMap fun i => Wire.encode .little n (offsets.length * n + i)
  let body := [5, 0, 1, 0] ++ Wire.encode .little 4 offsets.length ++ os ++ payload
  let escape := if fmt == .dwarf64 then [255, 255, 255, 255] else []
  escape ++ Wire.encode .little n body.length ++ body

private def problem {α : Type} : Except DecodeError α → Option DecodeError
  | .error e => some e
  | .ok _ => none

-- Unsorted, repeated targets. Every RLE kind occurs. An opaque gap
-- appears before the selected list. The first list describes no PCs.
private def allCodes : List UInt8 :=
  [1, 1, 4, 3, 4, 2, 0, 1, 3, 1, 2, 5, 30, 4, 0, 2, 6, 40, 45, 7, 50, 1, 6, 9, 9, 0]

private def expected : List Span :=
  [⟨23, 24⟩, ⟨10, 20⟩, ⟨20, 22⟩, ⟨30, 32⟩, ⟨40, 45⟩, ⟨50, 51⟩]

private def mixed (f : Wire.Format) (i : Nat) : Option (List Span) := do
  let prior := table .dwarf32 [] [0]
  let data := cur (prior ++ table f [3, 0, 3] ([0, 0, 255] ++ allCodes))
  let base := prior.length + f.lengthSize + 8
  let target := base + 3 * f.offsetSize
  let ref := ListRef.indexed ⟨.rnglists, base⟩ i
  let src ← (sectionCursor (fun _ => some data.data) .ranges .v5 f ref).toOption
  (ranges ⟨ctx, f, src, none, some [target, target + 3]⟩ ref).toOption

#guard mixed .dwarf32 0 == some expected
#guard mixed .dwarf64 2 == some expected
#guard mixed .dwarf64 1 == some []
#guard mixed .dwarf32 3 == none

private def direct (os : List Nat) (bs : List UInt8) (target := 0)
    (starts : Option (List Nat) := none) : Except DecodeError (List Span) :=
  ranges ⟨ctx, .dwarf32, cur (table .dwarf32 os bs), none, starts⟩
    (.direct ⟨.rnglists, 12 + 4 * os.length + target⟩)

#guard problem (direct [0, 1] [6, 0, 2, 0] 1) == some .badIndex
#guard problem (direct [1, 0] [6, 0, 2, 0]) == some .badIndex
#guard problem (direct [0] [0, 0] 1) == some .badIndex
#guard problem (direct [0] [0] 0 (some [17])) == some .badTable
#guard problem (direct [] [0, 0] 1) == some .badIndex
#guard (direct [] [0, 255, 0] 2 (some [12, 14])).toOption == some []
#guard problem (direct [] [6, 2, 6, 6, 5, 9, 0]) == some .overlappingRanges
#guard problem (direct [] [7, 255, 1, 0]) == some .badRange
#guard problem (direct [] [6, 4, 3, 0]) == some .badRange
#guard problem (direct [] [4, 1, 2, 0]) == some .missingBase
#guard problem (direct [] [3, 9, 2, 0]) == some (.noAddress 9)
#guard problem (direct [] [8]) == some (.unsupportedListOp 8)
#guard problem (direct [] [1, 0x80]) == some (.wire .truncated)
#guard problem (direct [] [6, 2, 3]) == some (.wire .truncated)
#guard problem (direct [] [0] 0 (some (List.replicate 1025 12))) == some .badTable

private def raw (bs : List UInt8) (ref := ListRef.direct ⟨.rnglists, 12⟩) :
    Except DecodeError (List Span) :=
  ranges ⟨ctx, .dwarf32, cur bs, none, none⟩ ref

#guard problem (raw [9,0,0,0,4,0,1,0,0,0,0,0,0]) == some .wrongVersion
#guard problem (raw [9,0,0,0,5,0,2,0,0,0,0,0,0]) == some .badWidth
#guard problem (raw [9,0,0,0,5,0,1,1,0,0,0,0,0]) == some .segmented
#guard problem (raw [9,0,0,0,5,0,1,0,1,0,0,0,0]) == some (.wire .truncated)
#guard problem (raw (table .dwarf64 [] [0])) == some .badWidth
#guard problem (raw (table .dwarf32 [] [0]) (.direct ⟨.loclists, 12⟩)) == some .wrongSection
#guard problem (raw (table .dwarf32 [] [0]) (.indexed ⟨.rnglists, 12⟩ 0)) == some .badIndex
#guard problem (raw (table .dwarf32 [] [6, 2, 3] ++ [0])) == some (.wire .truncated)

private def legacy : Wire.Cursor := cur [255, 10, 0, 4, 1, 1, 0, 0]

example : Encoded old none legacy [⟨10, 14⟩] ⟨legacy.data, 8, 8, by decide⟩ := by
  apply (readSpans_iff ..).mp
  rfl

private def absolute : Wire.Cursor := cur [6, 10, 14, 0]

example : Encoded ctx none absolute [⟨10, 14⟩] ⟨absolute.data, 4, 4, by decide⟩ := by
  apply (readSpans_iff ..).mp
  rfl

private def legacyGap : Input :=
  ⟨old, .dwarf32, cur ([0, 0, 77] ++ legacy.bytes), none, some [0, 3]⟩

#guard (ranges legacyGap (.direct ⟨.ranges, 3⟩)).toOption == some [⟨10, 14⟩]
#guard problem (ranges legacyGap (.direct ⟨.ranges, 9⟩)) == some .badIndex
#guard problem (ranges legacyGap (.indexed ⟨.ranges, 0⟩ 0)) == some .wrongVersion

-- A bounded unavailable description masks the default. Scope equality
-- matters even if a changed high endpoint is far from the current PC.
private def claims : Claims :=
  { scope := ⟨ctx, .dwarf32, cur (table .dwarf32 [0] [6, 10, 20, 0]), none, none⟩
    rangeRef := .indexed ⟨.rnglists, 12⟩ 0
    localSection := cur (table .dwarf32 [2, 0] [0, 99, 7, 10, 11, 0, 5, 1, 0x50, 0])
    localStarts := none, localRef := .direct ⟨.loclists, 22⟩ }

private def valid (pc stop value : Nat) : Option Bool := do
  let p ← claims.link.toOption
  let m : Machine := { size := .byte, pc, reg := fun _ => some 7, mem := fun _ => none }
  let frame := Locations.single (.whole (.register 0))
  (p.check [⟨10, stop⟩] frame m 7 5 ⟨8, value, none⟩).toOption

#guard valid 11 20 7 == some true
#guard valid 11 19 7 == some false
#guard valid 11 20 8 == some false
#guard valid 10 20 7 == some false
#guard valid 20 20 7 == some false

end Silmaril.Dwarf.Location.RangeLists.Tests
