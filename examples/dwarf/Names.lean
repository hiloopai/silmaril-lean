module

import Silmaril.Dwarf.Names.Thms
meta import Silmaril.Dwarf.Names.Defs

open Silmaril.Dwarf Wire Names

example : lookupAddress [⟨42, 10, 3⟩] 13 = [] := by decide +kernel
example : lookupAddress [⟨42, 10, 3⟩] 10 = [42] := by decide +kernel
example : validate [Symbol.mk [65] 0 4] [⟨[65], 0, 5⟩] = false := by decide +kernel
example : bucketsOk [1, 0] [2, 4] = true := by decide +kernel
example : bucketsOk [2, 0] [2, 4] = false := by decide +kernel

private def readSet {α : Type} (parser : Parser α) (path : String) : IO α := do
  let data ← IO.FS.readBinFile path
  let short := data.extract 0 (data.size - 1)
  if (parser.run (.ofBytes short)).isOk then throw (IO.userError "accepted a short set")
  match parser.run (.ofBytes data) with
  | .error err => throw (IO.userError (reprStr err))
  | .ok (v, rest) =>
    unless rest.remaining == 0 do throw (IO.userError "unexpected second set")
    return v

private def number (s : String) : IO Nat :=
  match s.toNat? with
  | none => throw (IO.userError "expected integer")
  | some n => pure n

public def main (args : List String) : IO Unit := do
  let [dir, kind, sub, base, start, size] := args
    | throw (IO.userError "expected directory, profile, two DIE offsets, PC and size")
  let expected : List Symbol := [⟨"main".toUTF8.data.toList, 0, ← number sub⟩,
    ⟨"int".toUTF8.data.toList, 0, ← number base⟩]
  let symbols ← if kind == "names" then do
      let str ← IO.FS.readBinFile (dir ++ "/str")
      readSet (nameIndex .little str true) (dir ++ "/names")
    else do
      let names ← readSet (publicNames .little) (dir ++ "/pubnames")
      let types ← readSet (publicNames .little) (dir ++ "/pubtypes")
      pure (names ++ types)
  unless validate symbols expected do throw (IO.userError s!"wrong symbol set {repr symbols}")
  if kind == "aranges" then
    let spans ← readSet (addressRanges .little) (dir ++ "/aranges")
    unless validate spans [⟨0, ← number start, ← number size⟩] do
      throw (IO.userError "aranges disagree with ELF main symbol")
  IO.println s!"Checked {kind} and {symbols.length} symbols"
