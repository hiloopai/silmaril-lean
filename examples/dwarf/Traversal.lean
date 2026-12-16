module

import Silmaril.Dwarf.Info.Traversal.Defs
meta import Silmaril.Dwarf.Info.Traversal.Defs

/-! Print section-relative boundaries for comparison with GNU readelf. -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

public def main (args : List String) : IO Unit := do
  let [path, domain] := args | throw (IO.userError "expected section directory and domain")
  let space ← match domain with
    | "info" => pure Space.info
    | "types" => pure Space.types
    | "dwo" => pure Space.dwo
    | _ => throw (IO.userError "unknown section domain")
  let dir := System.FilePath.mk path
  let abbr ← IO.FS.readBinFile (dir / "abbrev")
  let data ← IO.FS.readBinFile (dir / (if space == .types then "types" else "info"))
  let input : Sections := fun key =>
    if key == .abbrev then some abbr else if key == space.sectionId then some data else none
  match Traversal.decode .gnuFlags .little input 0 space with
  | .error err => throw (IO.userError (reprStr err))
  | .ok idx =>
    for t in idx.tables do
      IO.println s!"A {t.extent.start} {t.extent.stop}"
    for r in idx.records do
      match r with
      | .header h => IO.println s!"H {h.id.start} {h.first} {h.stop} {h.abbrevOffset}"
      | .event _ (.entry d) => IO.println s!"D {d.pos} {d.stop} {d.code}"
      | .event _ (.close i j) => IO.println s!"D {i} {j} 0"
