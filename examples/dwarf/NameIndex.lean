module

import Silmaril.Dwarf.Names.Inventory.Defs
meta import Silmaril.Dwarf.Names.Inventory.Defs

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

-- These producer fixtures have direct names and no indexed variable locations.
-- Derive requirements from every independently traversed DIE, including ones
-- that did not appear in the index. Reject facts outside this fixture profile.
private def facts (ctx : Links.Context) : Links.Result (List Inventory.Fact) := do
  let mut out := []
  for u in ctx.info.catalog.units do
    for d in u.entries do
      unless (Links.origins d).isEmpty do throw (.unsupported "inherited attributes" d.pos)
      if d.tag == 0x34 && (d.attribute 2).isSome then
        throw (.unsupported "variable location" d.pos)
      let decl ← match d.attribute 0x3c with
        | none => pure false
        | some ⟨_, _, .unsigned v⟩ => pure (v != 0)
        | _ => throw (.invalid "declaration")
      let name ← Links.effective ctx.info 3 ⟨u, d⟩ 1
      let linkage ← Links.effective ctx.info 0x6e ⟨u, d⟩ 1
      out := ⟨u.header.id, d.pos - u.header.id.start, d.tag, decl, name, linkage,
        d.attrs.map Info.Attribute.name, []⟩ :: out
  return out

private def inspect (ctx : Links.Context) (sec : String) (bytes : ByteArray) (count : Nat) :
    Except String (List Symbol) := do
  let mut c := Wire.Cursor.ofBytes bytes
  let mut symbols := []
  let mut tabs := []
  for _ in [0:count] do
    if sec == "names" then
      let (t, d) ← (Links.readChecked ctx 0 c .llvm).mapError reprStr
      tabs := t :: tabs
      c := d
    else
      let (s, d) ← ((Index.readPublic .little).run c).mapError reprStr
      let kind := if sec == "pubnames" then Links.PublicKind.names else .types
      (Links.checkPublic ctx 0 kind s).mapError reprStr
      symbols := s.symbols ++ symbols
      c := d
  unless c.remaining == 0 do throw "unexpected trailing bytes"
  if sec != "names" then return symbols
  let fs ← (facts ctx).mapError reprStr
  (Inventory.verifyFacts ctx 0 tabs fs).mapError reprStr
  let ks ← (Inventory.collect ctx.info.catalog 0 (Inventory.claims tabs)).mapError reprStr
  return ks.map fun k => ⟨k.name, k.unit.start, k.die⟩

public def main (args : List String) : IO Unit := do
  let [dir, version, count] := args | throw (IO.userError "expected path, version, set count")
  let path := System.FilePath.mk dir
  let ctx ← load path
  for sec in (if version == "5" then ["names"] else ["pubnames", "pubtypes"]) do
    match inspect ctx sec (← IO.FS.readBinFile (path / sec)) count.toNat! with
    | .error err => throw (IO.userError err)
    | .ok symbols =>
      for s in symbols do
        let some name := String.fromUTF8? ⟨s.name.toArray⟩ | throw (IO.userError "invalid name")
        IO.println s!"{name} {s.unit} {s.die}"
