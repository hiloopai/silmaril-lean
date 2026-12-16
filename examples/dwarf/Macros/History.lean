module

import Silmaril.Dwarf.Macros.Defs
meta import Silmaril.Dwarf.Macros.Defs

/-! Inspect linked sections or a standalone DWO. Never execute the compiler output. -/

open Silmaril.Dwarf Silmaril.Dwarf.Macros Silmaril.Dwarf.Macros.Directives

private def bytes (s : String) : Text := s.toUTF8.data.toList

private def object (root : String) : IO Line.Image := do
  let names : List (Wire.Section × String) :=
    [(.info,"info"), (.abbrev,"abbrev"), (.line,"line"), (.lineStr,"line_str"),
     (.str,"str"), (.strOffsets,"str_offsets"), (.macinfo,"macinfo"), (.macroInfo,"macro")]
  let mut sections : Info.Sections := fun _ => none
  for (id, name) in names do
    let p := System.FilePath.mk root / name
    if ← p.pathExists then
      let data ← IO.FS.readBinFile p
      let prev := sections
      sections := fun k => if k = id then some data else prev k
  return { objectId := 1, endian := .little, sections }

private def input (root file : String) : IO Line.Input := do
  let path := root ++ "/" ++ file
  let contents ← IO.FS.readBinFile path
  return { path := bytes path, bytes := contents.data.toList }

private def obj (name rhs : String) : Definition := ⟨bytes name, none, bytes rhs⟩

private def plus : Definition := ⟨bytes "PLUS", some [bytes "x"], bytes "(x+1)"⟩

/-- Written from main.c and more.h. No data from the macro section. -/
private def source : List Action :=
  [.enter ⟨none,0⟩ 10, .define ⟨some 10,1⟩ (obj "VALUE" "4"),
   .enter ⟨some 10,2⟩ 20, .define ⟨some 20,1⟩ plus,
   .define ⟨some 20,2⟩ (obj "FLAG" ""), .undefine ⟨some 20,3⟩ (bytes "FLAG"),
   .leave 20, .undefine ⟨some 10,3⟩ (bytes "VALUE"),
   .define ⟨some 10,4⟩ (obj "VALUE" "8"), .leave 10]

/-- Read the simple predefined object macros from a separate preprocessor
invocation on an empty translation unit. Reject unfamiliar spellings. -/
private def options (root : String) : IO (List Action) := do
  let mut result := []
  for line in ← IO.FS.lines (System.FilePath.mk root / "options") do
    if line.startsWith "#define " then
      let ["#define", name, rhs] := line.splitOn " "
        | throw (IO.userError "expected a single-token predefined macro")
      result := Action.define ⟨none,0⟩ (obj name rhs) :: result
    else if line.startsWith "#undef " then throw (IO.userError "unexpected predefined undef")
  if result.isEmpty then throw (IO.userError "missing predefined macros")
  return result.reverse

private def getResult {α : Type} : Except Macros.Error α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError (reprStr e))

public def main (args : List String) : IO Unit := do
  let [root, cc, v] := args | throw (IO.userError "expected ROOT COMPILER VERSION")
  let image ← object root
  let ctx ← getResult (openObjects image 0 (v == "dwo"))
  if (v = "dwo" ∨ (cc = "clang" ∧ v = "5")) then
    unless ctx.home.macros.root.entries.any (fun r =>
        match r with | .define _ (.indexed _) => true | _ => false) do
      throw (IO.userError "expected indexed definitions")
    if (text ctx.home none false (.indexed 65536)).isOk then
      throw (IO.userError "out-of-table index accepted")
  if v = "dwo" && (text ctx.home none false (.localString 0)).isOk then
    throw (IO.userError "direct split pointer accepted")
  let primary ← input root "main.c"
  let header ← input root "more.h"
  let n := if cc == "clang" && v == "5" then 1 else 2
  let obs : Line.Inputs := {
    invocation := ⟨bytes root, bytes root, 10⟩
    assigned := fun i => if i = n then some 20 else if i < n then some 10 else none
    opened := fun id => if id = 10 then some primary else if id = 20 then some header else none }
  unless Line.checkInputs ctx.home.source obs do throw (IO.userError "source mismatch")
  let opts ← options root
  let log ← getResult (history ctx obs 128)
  let wrong := { obs with opened := fun _ => some primary }
  if (history ctx wrong 128).toOption.isSome then throw (IO.userError "substituted header accepted")
  let script := opts ++ source
  let state ← if cc = "gcc" then getResult (checkHistory ctx obs 128 script) else do
    -- Check every emitted record, including the out-of-order suffix.
    let expected := (source ++ opts).map (·.spell .clangEmpty)
    unless log = expected do throw (IO.userError "unexpected Clang macro history")
    if (checkHistory ctx obs 128 script .clangEmpty).toOption.isSome then
      throw (IO.userError "accepted reordered options")
    let normalized := log.drop source.length ++ log.take source.length
    let some state := check .clangEmpty 10 normalized script
      | throw (IO.userError "Clang normalized script mismatch")
    pure state
  unless state.lookup (bytes "VALUE") = some (obj "VALUE" "8") ∧
      state.lookup (bytes "PLUS") = some plus ∧ state.lookup (bytes "FLAG") = none do
    throw (IO.userError "wrong surviving definitions")
  IO.println s!"{cc} {v} checked {log.length} macro events including {opts.length} predefined macros"
