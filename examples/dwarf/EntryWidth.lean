module

import Silmaril.Dwarf.Info.GnuViews.Wide.Defs
meta import Silmaril.Dwarf.Info.GnuViews.Wide.Defs

/-! Report the original inline entry-view width, value and companion PC. -/

open Silmaril.Dwarf.Info

public def main (args : List String) : IO Unit := do
  let [path, expected] := args | throw (IO.userError "expected directory and entry-view width")
  let dir := System.FilePath.mk path
  let abbr ← IO.FS.readBinFile (dir / "abbrev")
  let info ← IO.FS.readBinFile (dir / "info")
  let src : Sections := fun k => if k == .abbrev then some abbr else if k == .info then some info else none
  let idx ← match GnuViews.Wide.decode .little src 0 .info with
    | .ok idx => pure idx
    | .error err => throw (IO.userError (reprStr err))
  let old := GnuViews.decode .little src 0 .info
  unless (if expected == "1" then old.toOption == some idx else !old.isOk) do
    throw (IO.userError "unexpected data1-only traversal")
  for u in idx.units do
    for d in u.entries do
      for a in d.attrs do
        match GnuViews.Wide.project u.header d a with
        | some (.inlineEntry w n pc) => IO.println s!"{d.pos} {w.bytes} {n} {pc}"
        | some (.locations off loc) =>
          unless GnuViews.project u.header d a == some (.locations off loc) do
            throw (IO.userError "released location projection changed")
        | none => pure ()
