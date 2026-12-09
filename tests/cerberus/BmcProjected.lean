module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Check.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton

private meta def fixture (suffix : String) :=
  IO.FS.readFile s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

#eval show IO Unit from do
  let some p := Projected.decode (← fixture "projected") | throw (IO.userError "projected wire")
  let some it := p.executions.head? | throw (IO.userError "projected iteration")
  let some r := Enumerator.decode (← fixture "enumerator") | throw (IO.userError "enumerator wire")
  let some c := CatSource.decode (← fixture "cat-source") | throw (IO.userError "CAT wire")
  let some d := Dependencies.decode (← fixture "dependencies") | throw (IO.userError "dependency wire")
  let .ok s := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton wire")
  let check (e : Projected.Execution) := Projected.check {p with executions := [e]} r c d s
  unless check it do throw (IO.userError "same-call graph/receipt join")
  unless Projected.activeIds it == [0,1,2,3,5] && Projected.ordinaryIds it == [1,2,3,5] &&
      Projected.edges it "core" "rf" == [(1,2),(3,5)] &&
      Projected.edges it "core" "co" == [(0,1),(0,3),(1,3)] &&
      Projected.edges it "extra" "ctrl" == [(2,3)] && it.literals.length == 10 do
    throw (IO.userError "active relation or block inventory")
  let some co := it.relations.find? (fun rel => rel.role == "core" && rel.edges == [(0,1),(0,3),(1,3)]) |
    throw (IO.userError "co readout")
  let some init := it.active.find? (·.aid == 0) | throw (IO.userError "initial action")
  let modify (f : Projected.Relation → Projected.Relation) := {it with relations := it.relations.map fun rel =>
    if rel.keys == co.keys then (f rel) else rel}
  let some load := it.readout 2 "primitive" | throw (IO.userError "guard load")
  let wrongLoc := {it with relations := it.relations.map fun rel =>
    if rel.role == "extra" && rel.edges.length == 25 then
      {rel with cells := rel.cells.map fun c => if c.ends == (2,2) then {c with bit := false} else c}
    else rel}
  let cases := [("initial action retained", {it with projected := init :: it.projected}),
    ("wrong thread", {it with threads := [-1,0]}),
    ("missing ordered pair", modify fun rel => {rel with cells := rel.cells.drop 1}),
    ("reversed endpoint", modify fun rel => {rel with returned := some [(3,1)]}),
    ("absent ordered edge", modify fun rel => {rel with returned := some [(1,3),(3,1)]}),
    ("initial order edge not removed", modify fun rel => {rel with returned := some rel.edges}),
    ("wrong read/read location bit", wrongLoc),
    ("block literal omitted", {it with literals := it.literals.drop 1}),
    ("wrong block root", {it with block := it.retExpr}),
    ("wrong primitive result", {it with retValue := load.value})]
  for (label,changed) in cases do
    if check changed then throw (IO.userError s!"unexpectedly accepted {label}")
