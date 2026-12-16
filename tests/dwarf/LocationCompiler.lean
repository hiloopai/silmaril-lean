module

import Silmaril.Dwarf.Location.Defs
meta import Silmaril.Dwarf.Location.Defs

/-! Compare the selected entries of linked compiler output with readelf's report. -/

open Silmaril.Dwarf Silmaril.Dwarf.Location

private def readSection (dir name : String) : IO Wire.Cursor := do
  return Wire.Cursor.ofBytes (← IO.FS.readBinFile (System.FilePath.mk dir / name))

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected decimal argument")
  return n

private def decoded {α : Type} : Except DecodeError α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

private def reference (sectionId : Wire.Section) (base index : String) : IO ListRef := do
  let off : Wire.Offset := ⟨sectionId, ← number base⟩
  if index == "-" then return .direct off
  return .indexed off (← number index)

public def main (args : List String) : IO Unit := do
  let packed := args.head? == some "--packed"
  let args := if packed then args.drop 1 else args
  let [dir, v, addr, rb, ri, lb, li, start, stop, reg, a, b, c, d] := args.take 14
    | throw (IO.userError "expected section directory, version, references and readelf row")
  let version : Version := if v == "5" then .v5 else .v4
  let mut ctx : Context := { size := .double, version }
  if addr != "-" then
    let (updated, _) ← decoded (readAddresses ctx ⟨.addr, ← number addr⟩ (← readSection dir "addr"))
    ctx := updated
  let ranges ← reference (ListKind.ranges.sectionId version) rb ri
  let localRef ← reference (ListKind.locations.sectionId version) lb li
  let rangeBytes ← readSection dir "ranges"
  let scope ← decoded (decodeRanges ctx rangeBytes ranges (some 0))
  let sections := fun id =>
    if id == ListKind.ranges.sectionId version then some rangeBytes.data else none
  let .ok rangeCursor := RangeLists.sectionCursor sections .ranges version .dwarf32 ranges
    | throw (IO.userError "missing range contribution")
  let input : RangeLists.Input := ⟨ctx, .dwarf32, rangeCursor, some 0, none⟩
  let checked ← decoded (RangeLists.ranges input ranges)
  unless checked == scope do throw (IO.userError "range readers disagree")
  let directory ← decoded (RangeLists.lookup input .ranges ranges)
  let afterList ← decoded (RangeLists.endAt input .ranges directory.target)
  for pos in [directory.target.pos + 1:afterList.pos] do
    let off : Wire.Offset := ⟨ListKind.ranges.sectionId version, pos⟩
    unless (RangeLists.lookup input .ranges (.direct off)).toOption.isNone do
      throw (IO.userError "accepted an interior range-list offset")
  let src ← readSection dir "locations"
  let locs ← decoded ((if packed then ByteLists.decode else decodeLocations)
    ctx src localRef (some 0))
  if packed then
    let l ← decoded (ByteLists.lookup ctx src localRef)
    for pos in [l.start.pos + 1:l.rest.pos] do
      let off : Wire.Offset := ⟨ListKind.locations.sectionId version, pos⟩
      unless (ByteLists.lookup ctx src (.direct off)).toOption.isNone do
        throw (IO.userError "accepted an interior list offset")
  let actual : List Span := [⟨← number a, ← number b⟩, ⟨← number c, ← number d⟩]
  unless sameScope scope actual do
    throw (IO.userError "DW_AT_ranges differs from function extents in the symbol table")
  let lo ← number start
  let hi ← number stop
  let r ← number reg
  unless locs.entries.any (fun b => b.range == Span.mk lo hi) do
    throw (IO.userError "missing bounded entry")
  let regs ← (args.drop 14).mapM number
  if regs.length != 16 then throw (IO.userError "expected all x86-64 general-purpose registers")
  let m : Machine :=
    { size := .double, pc := lo, reg := fun n => regs[n]?, mem := fun _ => none }
  let e : Expected := ⟨32, 33 + 9, some [⟨.register r, 32, 0⟩]⟩
  unless (verifyAtPC actual locs m none e).toOption == some true do
    throw (IO.userError "location differs from the live register observation")
  unless (verifyAtPC actual locs m none { e with value := 41 }).toOption == some false do
    throw (IO.userError "wrong value accepted")
  if packed then
    let claims : RangeLists.Claims := ⟨input, ranges, src, none, localRef⟩
    let linked ← decoded claims.link
    let frames := Locations.single (← decoded (decodeExpression ctx (← readSection dir "frame").bytes))
    let cc ← IO.FS.readFile (System.FilePath.mk dir / "compiler")
    let sp := regs[7]!
    let base := if cc == "gcc" then sp + 8 else sp
    let live := { m with cfa := some (sp + 8) }
    unless (linked.check actual frames live base 64 e).toOption == some true do
      throw (IO.userError "range, frame and local checks disagree")
    unless (linked.check (actual.take 1) frames live base 64 e).toOption == some false do
      throw (IO.userError "incomplete scope accepted")
    unless (linked.check actual frames live (base + 1) 64 e).toOption == some false do
      throw (IO.userError "changed frame accepted")
