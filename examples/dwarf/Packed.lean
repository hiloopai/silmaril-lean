module

import Silmaril.Dwarf.Info.Packed.Defs
meta import Silmaril.Dwarf.Info.Packed.Defs

/-! Pack relocated sections and compare record boundaries with GNU readelf. -/

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed

private def load (path : System.FilePath) : IO View := do
  let bs ← IO.FS.readBinFile path
  let pages := Array.ofFn fun k : Fin ((bs.size + 31) / 32) =>
    let pos := k.val * 32
    Wire.decode .little (bs.extract pos (pos + 32)).data.toList
  let v := View.pages bs.size fun k => pages[k]?.getD 0
  for pos in [0:bs.size:512] do
    unless v.check bs pos (min 512 (bs.size - pos)) do throw (IO.userError "packing mismatch")
  return v

private def report (m : Framing.Mark) : IO Unit := do
  let code := match m.code with | none => "H" | some n => toString n
  IO.println s!"{m.owner.start} {m.extent.start} {m.extent.stop} {code}"

private def stream (m : Machine) : IO Unit := do
  let mut st := Framing.initial
  while st.pos < m.info.size || st.active.isSome do
    let some (x, next) := m.step st | throw (IO.userError s!"bad record at {st.pos}")
    report x
    st := next

private def seek (m : Machine) (goal : Nat) : IO Unit := do
  let mut st := Framing.initial
  repeat
    let some (result, next) := m.probe st 128 goal | throw (IO.userError s!"bad segment at {st.pos}")
    match result with
    | .pending => st := next
    | .answer none => IO.println "absent"; break
    | .answer (some x) => report x; break

public def main (args : List String) : IO Unit := do
  let [path, mode] := args | throw (IO.userError "expected directory and stream or offset")
  let dir := System.FilePath.mk path
  let info ← load (dir / "info")
  let abbr ← load (dir / "abbrev")
  match start .gnuFlags info abbr 0 .info with
  | .error e => throw (IO.userError (reprStr e))
  | .ok m =>
    if mode == "stream" then stream m
    else
      let some goal := mode.toNat? | throw (IO.userError "expected stream or offset")
      seek m goal
