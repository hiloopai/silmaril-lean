module

import Silmaril.Dwarf.Info.Framing.Defs
meta import Silmaril.Dwarf.Info.Framing.Defs

/-! Stream original section offsets in chunks or probe one late offset. -/

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Framing

private def requireOk {α : Type} (result : Except Error α) : IO α :=
  match result with
  | .error err => throw (IO.userError (reprStr err))
  | .ok val => pure val

private def report (m : Mark) : IO Unit := do
  let code := match m.code with | none => "H" | some n => toString n
  IO.println s!"{m.owner.start} {m.extent.start} {m.extent.stop} {code}"

/-- The large-unit path never requests a full scan or a strict tree. -/
private def seek (s : Session) (goal : Nat) : IO Unit := do
  let mut cp := s.begin
  repeat
    let (result, next) ← requireOk (cp.probe 128 goal)
    match result with
    | .pending => cp := next
    | .answer none => IO.println "absent"; break
    | .answer (some m) => report m; break

private def compareSmall (s : Session) (src : Sections) (opaqueNames : Bool) : IO Unit := do
  let (all, finish) ← requireOk s.scan
  match Traversal.decode .gnuFlags .little src 0 .info with
  | .error err =>
    unless opaqueNames do throw (IO.userError (reprStr err))
    -- The unversioned table scan reports its v5 error. Check the exact
    -- unsupported name under this CU's own version as well.
    let .error (.unsupported "attribute" a) := decode .gnuFlags .little src 0 .info
      | throw (IO.userError "expected unsupported attribute")
    unless [0x2137, 0x2138].contains a do throw (IO.userError s!"unexpected name {a}")
  | .ok idx =>
    if opaqueNames || idx.records.map project != all then
      throw (IO.userError "unexpected strict traversal")
  let mut cp := s.begin
  let mut remaining := all
  while !s.finished cp.state do
    let (ms, next) ← requireOk (cp.advance 3 s.data.size)
    unless !ms.isEmpty && ms == remaining.take 3 do throw (IO.userError "segment mismatch")
    for m in ms do report m
    remaining := remaining.drop ms.length
    cp := next
  unless remaining.isEmpty && cp.state == finish do throw (IO.userError "final state mismatch")

public def main (args : List String) : IO Unit := do
  let [path, mode] := args | throw (IO.userError "expected directory and strict, opaque or offset")
  let dir := System.FilePath.mk path
  let abbr ← IO.FS.readBinFile (dir / "abbrev")
  let data ← IO.FS.readBinFile (dir / "info")
  let src : Sections
    | .abbrev => some abbr
    | .info => some data
    | _ => none
  let s ← requireOk (start .gnuFlags .little src 0 .info)
  match mode with
  | "strict" => compareSmall s src false
  | "opaque" => compareSmall s src true
  | _ =>
    let some goal := mode.toNat? | throw (IO.userError "invalid goal")
    seek s goal
