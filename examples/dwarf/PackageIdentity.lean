module

import Silmaril.Dwarf.Package.Thms
meta import Silmaril.Dwarf.Package.Original.Defs

/-! Check every row of real split packages, then compare storage with the C declarations. -/

open Silmaril.Dwarf Silmaril.Dwarf.Package
open Types.Entries.Closure (Compiler Table)

private def files (dir : System.FilePath) : IO Sections := do
  let mut xs := []
  for s in Kind.cu.allowed ++ [.str, .addr, .cuIndex, .tuIndex] do
    let path := dir / s.name
    if ← path.pathExists then xs := (s, ← IO.FS.readBinFile path) :: xs
  return fun s => xs.lookup s

-- Independently asserted in the C translation units. Same layout, distinct names.
private def ir (suffix : String) : Compiler where
  shapes
    | 7 => some (.base .signed 4)
    | 9 => some (.record .structureType 4 [⟨some "number", 7, 0, 32, false⟩])
    | _ => none
  facts
    | 7 => some ⟨[(0x24, "int")], some (4, [])⟩
    | 9 => some ⟨[(0x13, "R" ++ suffix)], some (4, [⟨.field, .publicAccess, some 4⟩])⟩
    | _ => none

private def key (t : Table) (i : Nat) : Nat :=
  match t.graph.lookup i with
  | some (.base ..) => 7
  | _ => 9

private def check (pkg exe : Sections) (originals : List Sections) (tu : Bool) :
    Except String Unit := do
  let some cu := pkg .cuIndex | throw "missing CU index"
  let src : Input := ⟨5, .little, pkg, cu, pkg .tuIndex⟩
  let cfg : Config := { profile := .gnuFlags }
  let b ← (Package.read src cfg).mapError reprStr
  unless b.dir.cu.rows.size == 2 && b.dir.tu.rows.size == (if tu then 2 else 0) do
    throw "wrong index counts"
  let sks ← (Info.decode cfg.profile .little exe 8 .info).mapError reprStr
  unless sks.length == 2 do throw "wrong skeleton count"
  for (sk, name) in sks.zip ["a", "b"] do
    let .skeleton id := sk.header.kind | throw "missing skeleton"
    let pair ← (b.pair ⟨8, exe⟩ sk.header.id.start id).mapError reprStr
    unless (pair.attribute? 0x10).map Prod.fst == some sk.header.id &&
        (pair.attribute? 0x72).isNone do throw "incorrect inheritance"
    let [var] := pair.split.entries.filter (·.tag == 0x34) | throw "expected one variable"
    let source : Info.Target := ⟨pair.split, var⟩
    unless (← (b.info.name source).mapError reprStr) == name.toUTF8.data.toList do
      throw "variable belongs to a different skeleton"
    let (root, t) ← (b.verifyType source 9 .low key (ir name)).mapError reprStr
    unless root.owner.header.kind.primary.isSome == tu && t.targets.size == 2 do
      throw "wrong root type"
    if (b.verifyType source 9 .low key (ir "other")).isOk then throw "accepted wrong name"
    if (b.pair ⟨8, exe⟩ (sk.header.id.start + 1) id).isOk then throw "accepted wrong offset"
    if (b.pair ⟨5, exe⟩ sk.header.id.start id).isOk then throw "conflated objects"
  for r in b.rows do
    let [original] := originals.filter (b.matchesOriginal r)
      | throw "missing or ambiguous original bytes or changed DIE strings"
    if b.matchesOriginal r (fun s => if s == .str then none else original s) then
      throw "accepted loss of original indexed strings"
    let some x := b.dir.cell? r.key .abbrev | throw "missing abbreviations"
    unless r.unit.header.abbrevOffset == x.start.value + r.raw.header.abbrevOffset do
      throw "incorrect abbreviation base"
    if (b.dir.translate? r.key ⟨.abbrev, x.size⟩ 1).isSome then throw "crossed partition"
  let some info := pkg .info | throw "missing info"
  let replace := fun k bytes =>
    { src with sections := fun s => if s == k then some bytes else pkg s }
  if (directory (replace .info (info.push 0))).isOk then throw "accepted unindexed bytes"
  let some x := b.dir.cu.entries.find? (·.start.sectionId == .info) | throw "missing CU"
  let offset := x.start.value + 12
  let corrupt := ByteArray.mk (info.data.set! offset (info.data[offset]! ^^^ 1))
  let .error (.identity _) := Package.read (replace .info corrupt) cfg
    | throw "accepted wrong split header ID"
  if tu then
    if (directory { src with tuIndex := none }).isOk then throw "ignored TU contributions"
    let some pool := pkg .str | throw "missing string pool"
    let some text := String.fromUTF8? pool | throw "fixture needs UTF-8"
    let changed := (text.replace "number" "Number").toUTF8
    let .error (.catalog (.mismatch "type signature")) := Package.read (replace .str changed) cfg
      | throw "accepted a modified primary with its old signature"

public def main (args : List String) : IO Unit := do
  let [dir, mode] := args | throw (IO.userError "expected fixture directory and mode")
  let pkg ← files (System.FilePath.mk dir / "pkg")
  let exe ← files (System.FilePath.mk dir / "exe")
  let tu := mode == "gcc-tu"
  let names := ["a", "b"] ++ (if tu then ["a-second", "b-second"] else [])
  let originals ← names.mapM fun (name : String) => files (System.FilePath.mk dir / name)
  match check pkg exe originals tu with
  | .error msg => throw (IO.userError msg)
  | .ok () => IO.println s!"{mode} verified package rows, skeletons, storage and mutations"
