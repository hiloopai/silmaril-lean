module

import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Thms
meta import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Schema.ClusteredSecondary
open BTree.Wire.Tree (Assembly cellEntry?)

-- Even equal lengths and equal support cannot count repeated projections.
private abbrev x : List Value := [.null, .integer 5, .integer 4]
private abbrev y : List Value := [.integer 0, .integer 5, .integer 4]

example : [x,x,y].length = [x,y,y].length ∧ [x,x,y] ⊆ [x,y,y] ∧ [x,y,y] ⊆ [x,x,y] ∧
    ¬ [x,x,y].Perm [x,y,y] := by decide +kernel

private def interior (a : Assembly) : Bool :=
  match a.tree with
  | .leaf _ => false
  | .node page children =>
    page.cells.length == 2 && children.length == 3 &&
    children.all (fun t => match t with | .leaf _ => true | _ => false) &&
    page.cells.all (fun c => match cellEntry? c with
      | some (.indexRecord raw) => a.entries.count (.indexRecord raw) == 1
      | _ => false)

private def ascending : List Schema.Clustered.Row :=
  (List.range' 1 120).map fun i =>
    ⟨Int64.ofNat i, if i > 60 then some 1 else none, Int64.ofNat (1000 - i)⟩

private def va (v a b : Int64) : List Value := [.integer v, .integer a, .integer b]

private def check (dir : System.FilePath) (name : String) : IO Unit := do
  let file : Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
  let s ← IO.ofExcept ((Integrity.WholeImage.read file ⟨16, 3, 8192, 1⟩).mapError reprStr)
  let b ← IO.ofExcept ((Schema.ClusteredSecondary.bind s).mapError reprStr)
  let err := IO.userError s!"failed comparison control: {name}"
  let result := b.corresponds?
  if name == "primary" then
    unless result.isNone && b.owner.rows?.isNone && b.tuples?.isSome do throw err
    return
  let some rows := b.owner.rows? | throw err
  if name == "width" || name == "decode" then
    let some e := b.secondary.tree.assembly.entries.getLast? | throw err
    unless result.isNone && b.tuple? e == none &&
        (decodeTuple? e).map List.length == (if name == "width" then some 2 else none) do throw err
    return
  let some actual := b.tuples? | throw err
  let expected := rows.map b.project
  if name == "interior" || name == "interior-stale" then
    let stream := ascending.map (fun r => [r.tail, .integer r.a, .integer r.b])
    unless interior b.owner.primary.tree.assembly && interior b.secondary.tree.assembly &&
        rows == ascending.reverse do throw err
    if name == "interior" then
      unless actual == stream && result == some true do throw err
    else
      unless actual == stream.set 38 (va 0 39 961) && result == some false &&
          actual.map b.plan.gather? == stream.map b.plan.gather? do throw err
    return
  let wanted := va 22 5 4
  let other := va 22 5 (-3)
  let good := [[.null, .integer 1, .integer (-3)], va 11 (-2) 7, other, wanted]
  unless rows.length == 4 && decide (Schema.Clustered.UniqueKeys rows) do throw err
  match name with
  | "ab" => unless actual != expected && result == some true do throw err
  | "va" => unless actual == good && result == some true do throw err
  | "reverse" => unless actual != good && result == some true do throw err
  | "extra" =>
    let orphan := va 22 5 6
    let pk := b.plan.gather? orphan
    unless result == some false && actual == good ++ [orphan] &&
        pk == some [.integer 6, .integer 5] && !(expected.map b.plan.gather?).contains pk do throw err
  | _ =>
    unless result == some false && expected.count wanted == 1 && actual.count wanted == 0 do throw err
    match name with
    | "missing" => unless actual == good.take 3 do throw err
    | "stale" =>
      let stale := va 23 5 4
      unless actual == good.take 3 ++ [stale] && !expected.contains stale &&
          actual.map b.plan.gather? == good.map b.plan.gather? do throw err
    | "duplicate" =>
      unless actual.length == rows.length && actual.count other == 2 && expected.count other == 1 do throw err
    | _ => throw err

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected scratch directory")
  for name in ["ab", "va", "reverse", "missing", "extra", "duplicate", "stale", "width", "decode",
      "primary", "interior", "interior-stale"] do
    check (System.FilePath.mk folder) name
  IO.println "complete tuple comparison, multiplicity, stops and both interior traversals passed"
