module

import Silmaril.Dwarf.Info.Payload.Defs
meta import Silmaril.Dwarf.Info.Payload.Defs

/-! Emit the ordered DIE and attribute positions for the readelf comparison. -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

private def positions (sections : Sections) : Except Error (List String) := do
  let [u] ← decode .gnuFlags .little sections 0 .info | throw (.invalid "expected one CU")
  let abbr ← (Wire.resolve sections ⟨.abbrev, u.header.abbrevOffset⟩).mapError Error.wire
  let (table, _) ← Read.abbreviations .gnuFlags u.header.version abbr
  let mut rows := []
  for ev in Event.entry u.root :: u.body do
    match ev with
    | .close pos _ => rows := s!"D {pos} 0" :: rows
    | .entry d =>
      rows := s!"D {d.pos} {d.code}" :: rows
      let atDie ← (Wire.resolve sections ⟨.info, d.pos⟩).mapError Error.wire
      let (span, _) ← Read.field (Wire.take (d.stop - d.pos)) atDie
      let (code, cur) ← Read.field Wire.uleb span
      let some decl := table.find? (·.code == code) | throw (.missing "declaration")
      let mut c := cur
      let mut attrs := []
      for s in decl.specs do
        let (a, next) ← Read.readAttribute .little u.header s c
        attrs := a :: attrs
        let suffix := match a.form, a.value with
          | 0x21, .signed n => s!" {n}"
          | _, _ => ""
        rows := s!"A {c.pos} {a.form}{suffix}" :: rows
        c := next
      unless c.pos == d.stop && attrs.reverse == d.attrs do throw (.invalid "DIE payload")
  return (s!"E {u.header.stop}" :: rows).reverse

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a directory of relocated sections")
  let info ← IO.FS.readBinFile (System.FilePath.mk dir / "info")
  let abbr ← IO.FS.readBinFile (System.FilePath.mk dir / "abbrev")
  let sections : Sections
    | .info => some info
    | .abbrev => some abbr
    | _ => none
  match positions sections with
  | .error err => throw (IO.userError (reprStr err))
  | .ok rows => rows.forM IO.println
