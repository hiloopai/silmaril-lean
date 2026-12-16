module

import Silmaril.Dwarf.Macros.Thms
meta import Silmaril.Dwarf.Macros.Defs

open Silmaril.Dwarf Wire Macros

private def loop : MacroUnit := ⟨0, [.includeUnit 0]⟩

example : (trace [loop] 0 4).toOption = none := by decide +kernel
example : (trace [loop] 2 4).toOption = none := by decide +kernel
example : validate [.leave] [.leave] = false := by decide +kernel
example : validate [.define 0 [65]] [.undefine 0 [65]] = false := by decide +kernel

private def repeatUnit : List MacroUnit :=
  [⟨0, [.includeUnit 9, .includeUnit 9]⟩, ⟨9, [.event (.define 1 [65])]⟩]

example : (trace repeatUnit 0 5).toOption = some [.define 1 [65], .define 1 [65]] := by
  decide +kernel

private def source : List Event :=
  [.enter 0 ⟨0, 1⟩, .define 1 "VALUE 42".toUTF8.data.toList,
   .undefine 2 "VALUE".toUTF8.data.toList, .leave]

public def main (args : List String) : IO Unit := do
  let [file, strings, version] := args
    | throw (IO.userError "expected macro section, strings and version")
  let p ← match version with
    | "4" => pure (Profile.macinfo 0)
    | "5" => pure Profile.dwarf5
    | _ => throw (IO.userError "unsupported version")
  let bs ← IO.FS.readBinFile file
  let str ← IO.FS.readBinFile strings
  let .ok (units, rest) := (readSection .little p (some str)).run (.ofBytes bs)
    | throw (IO.userError "invalid macro section")
  let .ok log := trace units 0 4096 | throw (IO.userError "macro expansion failed")
  let short := bs.extract 0 (bs.size - 1)
  if ((readSection .little p (some str)).run (.ofBytes short)).isOk then
    throw (IO.userError "accepted a missing terminator")
  let userLog := log.dropWhile fun ev => match ev with
    | .define 0 _ => true
    | _ => false
  unless rest.remaining == 0 && validate userLog source do
    throw (IO.userError "macro history disagrees with source")
  IO.println s!"DWARF {version}, {units.length} units, {userLog.length} source events"
