module

import Silmaril.Dwarf.Line.Defs
meta import Silmaril.Dwarf.Line.Defs

/-! Exercise CU linkage with two independently supplied compiler inputs. -/

open Silmaril.Dwarf Silmaril.Dwarf.Line

private def bytes (s : String) : Path := s.toUTF8.data.toList

private def load (root : String) (name : String) : IO (Option ByteArray) := do
  let p := System.FilePath.mk root / name
  if ← p.pathExists then return some (← IO.FS.readBinFile p)
  return none

private def sections (root : String) : IO Info.Sections := do
  let info ← load root "info"
  let abbr ← load root "abbrev"
  let line ← load root "line"
  let str ← load root "str"
  let lineStr ← load root "line_str"
  let offsets ← load root "str_offsets"
  return fun
    | .info => info
    | .abbrev => abbr
    | .line => line
    | .str => str
    | .lineStr => lineStr
    | .strOffsets => offsets
    | _ => none

private def source (root name : String) : IO Input := do
  let full := root ++ "/" ++ name
  let contents ← IO.FS.readBinFile full
  return { path := bytes full, bytes := contents.data.toList }

private def ordinary (root compiler version : String) : IO Unit := do
  let image : Image := {
    objectId := 0, endian := .little, profile := .gnuFlags, sections := ← sections root }
  let primary ← source root "unit.c"
  let included ← source root "extra.h"
  let headerNo := if compiler == "clang" && version == "5" then 1 else 2
  let obs : Inputs := {
    invocation := ⟨bytes root, bytes root, 20⟩,
    assigned := fun n => if n == headerNo then some 30 else if n < headerNo then some 20 else none,
    opened := fun id => if id == 20 then some primary else if id == 30 then some included else none }
  let ut ← match checkUnit image 0 obs with
    | .error e => throw (IO.userError (reprStr e))
    | .ok ut => pure ut
  let missing := { obs with assigned := fun n => if n = headerNo then none else obs.assigned n }
  let wrong := { obs with opened := fun id => if id = 30 then some primary else obs.opened id }
  if checkInputs ut missing || checkInputs ut wrong then throw (IO.userError "Missing or wrong header accepted")
  if compiler == "clang" && version == "5" then
    let changed := { included with bytes := 0 :: included.bytes.drop 1 }
    let forged := { obs with opened := fun id => if id = 30 then some changed else obs.opened id }
    if checkInputs ut forged then throw (IO.userError "Accepted modified header contents")
  IO.println s!"{compiler} DWARF {version} checked {ut.table.matrix.files.size} numbered files"

private def split (root : String) : IO Unit := do
  let ctx : Context := {
    endian := .little, v4CompDir := [], v4AddressSize := 8, sections := ← sections root, split := true }
  match decodeAt ctx 0 with
  | .error e => throw (IO.userError (reprStr e))
  | .ok t =>
    let names := t.matrix.files.toList.map File.name
    unless names.contains (bytes "unit.c") && names.contains (bytes "extra.h") && t.ops.isEmpty do
      throw (IO.userError "Expected a file-only split contribution")
    IO.println s!"DWO checked {names.length} names"

public def main (args : List String) : IO Unit := do
  match args with
  | [root, compiler, version] => ordinary root compiler version
  | [root, "dwo"] => split root
  | [root, "digest"] =>
    for size in [0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 200] do
      let digest := Digest.md5 ((List.range size).map UInt8.ofNat)
      IO.FS.writeBinFile (System.FilePath.mk root / toString size) ⟨digest.toArray⟩
  | _ => throw (IO.userError "Expected ROOT COMPILER VERSION, ROOT dwo or ROOT digest")
