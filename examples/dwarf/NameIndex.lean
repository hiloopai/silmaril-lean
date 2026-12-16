module

import Silmaril.Dwarf.Names.Links.Defs
meta import Silmaril.Dwarf.Names.Links.Defs

/-! Inspect linked, little-endian ELF debug sections without running the image. -/

open Silmaril.Dwarf Silmaril.Dwarf.Names

private def loadSections (dir : System.FilePath) : IO Info.Sections := do
  let keys : List (Wire.Section × String) :=
    [(.info, "info"), (.abbrev, "abbrev"), (.str, "str"), (.strOffsets, "str_offsets")]
  let mut sections : Info.Sections := fun _ => none
  for (key, name) in keys do
    if ← (dir / name).pathExists then
      let data ← IO.FS.readBinFile (dir / name)
      sections := fun k => if k == key then some data else sections k
  return sections

private def requireOk {α : Type} : Links.Result α → IO α
  | .error err => throw (IO.userError (reprStr err))
  | .ok x => pure x

private def load (dir : System.FilePath) : IO Links.Context := do
  let sections ← loadSections dir
  let c ← requireOk (Links.localObject .gnuFlags .little 0 sections)
  unless ← (dir / "dwo").isDir do return c
  let split ← loadSections (dir / "dwo")
  let idx ← requireOk (Info.Traversal.decode .gnuFlags .little split 1 .dwo)
  let cat := { c.info.catalog with units := c.info.catalog.units ++ idx.units }
  return { c with info := ⟨cat, fun obj => if obj == 0 then sections else split, .little⟩ }

private def one (ctx : Links.Context) (sec : String) (c : Wire.Cursor) :
    Except String (List Symbol × Wire.Cursor) := do
  if sec != "names" then
    let (s, d) ← ((Index.readPublic .little).run c).mapError reprStr
    let kind := if sec == "pubnames" then Links.PublicKind.names else .types
    (Links.checkPublic ctx 0 kind s).mapError reprStr
    return (s.symbols, d)
  let (t, d) ← (Links.readChecked ctx 0 c .llvm).mapError reprStr
  let mut out := []
  for g in t.groups do
    for x in g.entries do
      let u ← (Links.owner ctx.info.catalog 0 x.owner).mapError reprStr
      out := ⟨g.name, u.header.id.start, x.die⟩ :: out
  return (out, d)

public def main (args : List String) : IO Unit := do
  let [dir, version, count] := args | throw (IO.userError "expected path, version, set count")
  let path := System.FilePath.mk dir
  let ctx ← load path
  for sec in (if version == "5" then ["names"] else ["pubnames", "pubtypes"]) do
    let mut c := Wire.Cursor.ofBytes (← IO.FS.readBinFile (path / sec))
    for _ in [0:count.toNat!] do
      match one ctx sec c with
      | .error err => throw (IO.userError err)
      | .ok (symbols, rest) =>
        for s in symbols do
          let some name := String.fromUTF8? ⟨s.name.toArray⟩ | throw (IO.userError "invalid name")
          IO.println s!"{name} {s.unit} {s.die}"
        c := rest
    unless c.remaining == 0 do throw (IO.userError "unexpected trailing bytes")
