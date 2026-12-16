module

import Silmaril.Dwarf.Info.GnuViews.Defs
import Silmaril.Dwarf.Info.Legality.Defs
meta import Silmaril.Dwarf.Info.GnuViews.Defs
meta import Silmaril.Dwarf.Info.Legality.Defs

/-! Check GNU view attributes using only the relocated Info and Abbrev sections. -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

private def inspect (src : Sections) (views : Bool) : Except Error (List String) := do
  let idx ← GnuViews.decode .little src 0 .info
  for p in [Profile.standard, .gnuFlags] do
    match Traversal.decode p .little src 0 .info with
    | .ok other =>
      if views || other != idx then throw (.mismatch "strict profile")
    | .error (.unsupported "attribute" n) =>
      unless views && [0x2137, 0x2138].contains n do throw (.unsupported "attribute" n)
    | .error err => throw err
  Legality.check ⟨idx.units, []⟩
  let mut rows := []
  for u in idx.units do
    for d in u.entries do
      for a in d.attrs do
        if a.name == 0x2137 || a.name == 0x2138 then
          let some pair := GnuViews.project u.header d a | throw (.invalid "GNU pair")
          let label := s!"{d.pos} {d.tag}"
          let row := match pair with
            | .locations off loc => s!"{label} locviews {off} {loc}"
            | .inlineEntry n pc => s!"{label} entry_view {n} {pc}"
          rows := row :: rows
  return rows.reverse

public def main (args : List String) : IO Unit := do
  let [path, mode] := args | throw (IO.userError "expected section directory and views or strict")
  unless ["views", "strict"].contains mode do throw (IO.userError "unknown mode")
  let dir := System.FilePath.mk path
  let info ← IO.FS.readBinFile (dir / "info")
  let abbr ← IO.FS.readBinFile (dir / "abbrev")
  let src : Sections := fun k => if k == .abbrev then some abbr else if k == .info then some info else none
  match inspect src (mode == "views") with
  | .error err => throw (IO.userError (reprStr err))
  | .ok rows => rows.forM IO.println
