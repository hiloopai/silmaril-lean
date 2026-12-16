module

import Silmaril.Dwarf.Info.Defs
meta import Silmaril.Dwarf.Info.Defs

/-! Run on the relocated section files produced by `tests/dwarf/info.sh`. -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

private def load (dir : System.FilePath) : IO Sections := do
  let keys : List (Wire.Section × String) :=
    [(.info, "info"), (.abbrev, "abbrev"), (.types, "types"), (.str, "str"),
     (.strOffsets, "str_offsets"), (.lineStr, "line_str")]
  let mut out : Sections := fun _ => none
  for (key, name) in keys do
    let path := dir / name
    if ← path.pathExists then
      let bytes ← IO.FS.readBinFile path
      out := fun k => if k == key then some bytes else out k
  return out

private def inspect (sections split : Sections) (mode : String) : Except Error String := do
  let info ← decode .gnuFlags .little sections 0 .info
  let types ← if (sections .types).isSome then
      decode .gnuFlags .little sections 0 .types else pure []
  let dwo ← if mode == "split" then decode .gnuFlags .little split 1 .dwo else pure []
  let cat : Catalog := { units := info ++ types ++ dwo }
  if mode == "split" then
    let [u] := info | throw (.invalid "skeleton count")
    let .skeleton id := u.header.kind | throw (.invalid "expected skeleton")
    let _ ← cat.splitPair id
  else if info.length < 2 then throw (.missing "second CU")
  if mode == "types" && !cat.units.any (·.header.kind.primary.isSome) then
    throw (.missing "type unit")
  cat.checkLinks
  if info.isEmpty || cat.references.isEmpty then throw (.missing "fixture DIEs")
  let entries := cat.units.flatMap DebugUnit.entries
  return s!"{cat.units.length} units, {entries.length} DIEs, {cat.references.length} links"

public def main (args : List String) : IO Unit := do
  let [dir, mode] := args | throw (IO.userError "expected section directory and fixture mode")
  match inspect (← load dir) (← load (System.FilePath.mk dir / "split")) mode with
  | .error err => throw (IO.userError (reprStr err))
  | .ok result => IO.println result
