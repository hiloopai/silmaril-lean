module

import Silmaril.Dwarf.Types.Entries.Thms
meta import Silmaril.Dwarf.Types.Entries.Defs

/-! # Validate the type of a local in a linked LP64 image -/

open Silmaril.Dwarf Silmaril.Dwarf.Types

private def sections (dir : System.FilePath) : IO Info.Sections := do
  let mut files := []
  for (k, f) in [(Wire.Section.info, "info"), (.types, "types"), (.abbrev, "abbrev"),
      (.str, "str"), (.strOffsets, "str_offsets")] do
    let file := dir / f
    if ← file.pathExists then files := (k, ← IO.FS.readBinFile file) :: files
  return fun k => files.lookup k

-- Restricted to the single linked object's direct strings and Clang DWARF32 strx1 table.
private def fixtureName (s : Info.Sections) (t : Info.Target) (a : Info.Attribute) :
    Option String := do
  let bytes ← match a.form, a.value with
    | 0x08, .octets bs => pure bs
    | 0x0e, .unsigned off => readString ⟨.str, off⟩
    | 0x25, .unsigned i => do
      let base ← t.owner.root.attribute 0x72
      guard (base.form == 0x17 && base.value == .unsigned 8 && t.owner.header.format == .dwarf32)
      let c ← (Wire.resolve s ⟨.strOffsets, 8 + 4 * i⟩).toOption
      let (off, _) ← (Wire.offset .little .dwarf32 .str c).toOption
      readString off
    | _, _ => none
  String.fromUTF8? ⟨bytes.toArray⟩
where
  readString (off : Wire.Offset) : Option (List UInt8) := do
    let c ← (Wire.resolve s off).toOption
    let (bs, _) ← (Info.Read.stringBytes c).toOption
    pure bs

-- A layout witness may be proposed from IR. Every size, member and reference
-- must also be reproduced from the distinct decoded type DIEs.
private def witness (nextByte : Nat) : Graph := Graph.ofTypes #[
  .record .structureType 16 [
    ⟨some "kind", 1, 0, 3, true⟩,
    ⟨some "flags", 1, 3, 5, true⟩,
    ⟨some "next", 2, nextByte * 8, 64, false⟩],
  .base .unsigned 4,
  .pointer 8 (some 0)]

-- Target facts independently checked by docs/ssa/dwarf/types.c.
private def ir : ABI
  | 40 => some (.record .structureType 16 [
      ⟨some "kind", 41, 0, 3, true⟩, ⟨some "flags", 41, 3, 5, true⟩,
      ⟨some "next", 42, 64, 64, false⟩])
  | 41 => some (.base .unsigned 4)
  | 42 => some (.pointer 8 (some 40))
  | _ => none

private def typeRef (t : Info.Target) : Option Info.Reference :=
  (t.die.attribute 0x49).bind Info.Attribute.reference?

private def check (s : Info.Sections) (tu : Bool) (v : Nat) : Except String Unit := do
  let units ← (Info.decode .gnuFlags .little s 0 .info).mapError reprStr
  let tus ← if (s .types).isSome then
    (Info.decode .gnuFlags .little s 0 .types).mapError reprStr else pure []
  let cat : Info.Catalog := { units := units ++ tus }
  cat.checkLinks.mapError reprStr
  let all := cat.units.flatMap fun u => u.entries.map fun d => Info.Target.mk u d
  let [localVar] := all.filter (fun t => t.die.tag == 0x34 &&
    ((t.die.attribute 0x03).bind (fixtureName s t)) == some "v")
    | throw "missing or ambiguous local v"
  let some ref := typeRef localVar | throw "missing local type"
  let bySig := match ref with | .signature _ => true | _ => false
  unless bySig == tu && Entries.version localVar == v do throw "wrong fixture mode"
  let src := localVar.owner.header.id
  let node ← (cat.resolve src ref).mapError reprStr
  let [kind, _, next] := Entries.children node | throw "wrong member count"
  let resolve := fun t : Info.Target => do
    let some r := typeRef t | throw "missing member type"
    (cat.resolve t.owner.header.id r).mapError reprStr
  let targets := #[node, ← resolve kind, ← resolve next]
  let c : Entries.Context := ⟨cat, targets, fixtureName s, .low, .gnuFlags⟩
  let actual := witness 8
  let root ← (c.verify src ref actual (40 + ·) ir 40).mapError reprStr
  unless root == 0 do throw "wrong root"
  let wrong := witness 4
  let .error .unsupportedOrWrongEntry := c.verify src ref wrong id wrong.lookup 0
    | throw "accepted a layout at odds with the DIEs"
  let .error (.layout .mismatch) := c.verify src ref actual id wrong.lookup 0
    | throw "accepted a layout at odds with IR"
  let unknown := { c with name? := fun _ _ => none }
  let .error .unsupportedOrWrongEntry := unknown.verify src ref actual (40 + ·) ir 40
    | throw "accepted a missing member name"
  -- At this independent snapshot the first byte contains kind = 5 and flags = 17.
  let m : Location.Machine := {
    size := .double, pc := 32, reg := fun _ => none,
    mem := fun a => if a == 96 || a == 97 then some 141 else none }
  let q : Entries.FieldQuery := ⟨[.field 1], .frame (-8), 96, 41, 17⟩
  let validateField := c.verifyField src ref actual (40 + ·) ir 40
  let .ok true := validateField q m (some 104) | throw "wrong flag bits"
  let .ok false := validateField q m (some 105) | throw "accepted equal bits at wrong address"
  let .ok false := validateField { q with value := 18 } m (some 104)
    | throw "accepted wrong value"
  let .error (.location .missingFrame) := validateField q m none
    | throw "accepted missing frame"
  if tu then
    let dup := { c with catalog.units := node.owner :: cat.units }
    let .error .unboundRoot := dup.verify src ref actual (40 + ·) ir 40
      | throw "accepted an ambiguous signature"

public def main (args : List String) : IO Unit := do
  let [dir, producer, ver] := args | throw (IO.userError "expected directory, producer and version")
  let some v := ver.toNat? | throw (IO.userError "invalid version")
  match check (← sections dir) (producer == "gcc-tu") v with
  | .error msg => throw (IO.userError msg)
  | .ok () => IO.println s!"{producer} DWARF {ver} validated local v and rejected mutations"
