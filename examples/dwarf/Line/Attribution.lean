module

import Silmaril.Dwarf.Line.Attribution.Defs
meta import Silmaril.Dwarf.Line.Attribution.Defs

/-! Compare coordinates with the original source and a symbol-table PC. -/

open Silmaril.Dwarf Silmaril.Dwarf.Line

private def bytes (s : String) : Path := s.toUTF8.data.toList

private def imageAt (dir : String) : IO Image := do
  let names : List (Wire.Section × String) :=
    [(.info,"info"), (.abbrev,"abbrev"), (.line,"line"), (.lineStr,"line_str"),
     (.str,"str"), (.strOffsets,"str_offsets")]
  let mut sections : Info.Sections := fun _ => none
  for (id, name) in names do
    let path := System.FilePath.mk dir / name
    if ← path.pathExists then
      let data ← IO.FS.readBinFile path
      let prev := sections
      sections := fun k => if k = id then some data else prev k
  return { objectId := 1, endian := .little, profile := .gnuFlags, sections }

private def input (dir name : String) : IO Input := do
  let path := dir ++ "/" ++ name
  let contents ← IO.FS.readBinFile path
  return { path := bytes path, bytes := contents.data.toList }

private def get {ε α : Type} [Repr ε] : Except ε α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

private def function (image : Image) (u : Info.DebugUnit) (name : String) : IO Bindings.DieId := do
  let d ← get (Info.select name u.entries fun d =>
    d.tag == 0x2e && (d.attribute 3).any fun a =>
      (image.infoContext.string u a).toOption == some (bytes name))
  return ⟨image.objectId, d.pos⟩

public def main (args : List String) : IO Unit := do
  let [dir, cc, version, address] := args | throw (IO.userError "expected DIR CC VERSION ADDRESS")
  let some addr := address.toNat? | throw (IO.userError "missing instruction address")
  let image ← imageAt dir
  let [before, u] ← get (Info.decode image.profile image.endian image.sections image.objectId .info)
    | throw (IO.userError "expected two CUs")
  let start := u.header.id.start
  let mainId ← function image u "main"
  let stepId ← function image u "step"
  let foreign ← function image before "before"
  let site ← get (Info.select "inline call" u.entries (·.tag == 0x1d))
  let call := Bindings.DieId.mk image.objectId site.pos
  let primary ← input dir "main.c"
  let header ← input dir "step.h"
  let zero := cc == "clang" && version == "5"
  let second := cc == "clang" && version == "4"
  let h := if cc == "clang" then 1 else 2
  let mainNo := if second then 2 else if zero then 0 else 1
  let obs : Inputs := {
    invocation := ⟨bytes dir, bytes dir, 10⟩
    assigned := fun n =>
      if n = h then some 20 else if n = mainNo ∨ (version = "5" ∧ n = 0) then some 10 else none
    opened := fun id => if id = 10 then some primary else if id = 20 then some header else none }
  let pc : PC := ⟨addr,0⟩
  let sample : Attribution.Samples := {
    points := [⟨.declaration mainId,10,3,none⟩, ⟨.declaration stepId,20,1,none⟩,
               ⟨.call call,10,4,some 10⟩]
    primary4 := if second then some mainNo else none
    pcs := [pc]
    sources := fun _ => [some ⟨20,2,3,0⟩]
    policy := if zero then .dwarf5Primary else .section214 }
  let ut ← get (Attribution.check image start obs sample)
  unless start > 0 && ut.stmtList > 0 do throw (IO.userError "expected nonzero offsets")
  if (Attribution.point ut obs (.declaration foreign) sample.policy false).isOk then
    throw (IO.userError "resolved another CU's declaration")
  if second && (checkUnit image start obs).isOk then
    throw (IO.userError "accepted primary number 2 under the original first-file policy")
  if zero && (Attribution.point ut obs (.call call)).isOk then
    throw (IO.userError "accepted zero as a file under section 2.14")
  if Attribution.agrees ut obs { sample with sources := fun _ => [some ⟨10,4,10,0⟩] } then
    throw (IO.userError "attributed the labeled instruction to its caller")
  let hits ← get (Attribution.lookup ut obs pc)
  IO.println s!"{cc} {version} CU {start} line table {ut.stmtList} checked 3 DIEs at PC {addr}, covering rows {hits.length}"
