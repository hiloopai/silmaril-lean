module

import Silmaril.Dwarf.Info.Legality.Defs
meta import Silmaril.Dwarf.Info.Legality.Defs

/-! Validate relocated sections together and print the checked reference destinations. -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

private def key : Space → String
  | .info => "info"
  | .types => "types"
  | .dwo => "dwo"

private def input (dir : System.FilePath) (space : Space) (id : Nat) : IO Legality.Input := do
  let data ← IO.FS.readBinFile (dir / (if space == .types then "types" else "info"))
  let abbr ← IO.FS.readBinFile (dir / "abbrev")
  return ⟨id, space, .little, fun k =>
    if k == .abbrev then some abbr else if k == space.sectionId then some data else none⟩

private def require {α : Type} : Except Error α → IO α
  | .ok x => pure x
  | .error err => throw (IO.userError (reprStr err))

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected section directory")
  let dir := System.FilePath.mk path
  let mut inputs := [← input dir .info 0]
  if ← (dir / "types").pathExists then inputs := inputs ++ [← input dir .types 0]
  if ← (dir / "split").pathExists then inputs := inputs ++ [← input (dir / "split") .dwo 1]
  let cat ← require (Legality.decode .gnuFlags inputs)
  for u in cat.units do
    let id := u.header.id
    for d in u.entries do
      for a in d.attrs do
        if let some ref := a.reference? then
          let src := s!"{key id.space} {d.pos} {a.name}"
          if a.name == 0x01 then
            let ev ← require (Legality.sibling u d ref)
            IO.println s!"{src} {key id.space} {(Traversal.Record.event id ev).extent.start}"
          else if [0x49, 0x69, 0x18].contains a.name then
            let t ← require (cat.resolve id ref)
            IO.println s!"{src} {key t.owner.header.id.space} {t.die.pos}"
