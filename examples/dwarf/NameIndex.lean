module

import Silmaril.Dwarf.Names.Index.Defs
meta import Silmaril.Dwarf.Names.Index.Defs

open Silmaril.Dwarf Silmaril.Dwarf.Names

private def one (v5 : Bool) (str : ByteArray) (c : Wire.Cursor) :
    Except String (List Symbol × Wire.Cursor) := do
  if !v5 then
    let (s, d) ← ((Index.readPublic .little).run c).mapError reprStr
    return (s.symbols, d)
  let (t, d) ← ((Index.read .little str .llvm).run c).mapError reprStr
  let mut out := []
  for g in t.groups do
    for x in g.entries do
      let .cu u := x.owner | throw "expected a CU"
      out := ⟨g.name, u, x.die⟩ :: out
  return (out, d)

public def main (args : List String) : IO Unit := do
  let [dir, version, count] := args | throw (IO.userError "expected path, version, set count")
  let path := System.FilePath.mk dir
  let v5 := version == "5"
  let str ← IO.FS.readBinFile (path / "str")
  for sectionName in (if v5 then ["names"] else ["pubnames", "pubtypes"]) do
    let mut c := Wire.Cursor.ofBytes (← IO.FS.readBinFile (path / sectionName))
    for _ in [0:count.toNat!] do
      match one v5 str c with
      | .error err => throw (IO.userError err)
      | .ok (symbols, rest) =>
        for s in symbols do
          let some name := String.fromUTF8? ⟨s.name.toArray⟩ | throw (IO.userError "invalid name")
          IO.println s!"{name} {s.unit} {s.die}"
        c := rest
    unless c.remaining == 0 do throw (IO.userError "unexpected trailing bytes")
