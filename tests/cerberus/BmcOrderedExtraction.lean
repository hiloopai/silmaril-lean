module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Ordered.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton

private meta def fixture (suffix : String) :=
  IO.FS.readFile s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

#eval show IO Unit from do
  let some o := Ordered.decode (← fixture "ordered") | throw (IO.userError "ordered wire")
  let some e := o.executions.head? | throw (IO.userError "ordered iteration")
  let some r := Enumerator.decode (← fixture "enumerator") | throw (IO.userError "enumerator wire")
  let some it := r.iterations.head? | throw (IO.userError "enumerator iteration")
  let some p := Projected.decode (← fixture "projected") | throw (IO.userError "projected wire")
  let some g := p.executions.head? | throw (IO.userError "projected iteration")
  unless Ordered.agreesEnumerator o r && e.iteration == it.ordinal && e.functionKey == p.functionKey do
    throw (IO.userError "wrong function or iteration")
  unless e.initialTid == -1 && e.raceFree &&
      Ordered.ids e.events == [5,3,2,1,0] && Ordered.ids e.projectedEvents == [5,3,2,1] do
    throw (IO.userError "raw action order or race status")
  unless (Ordered.ids e.events).isPerm (g.active.map Projected.Action.aid) &&
      (Ordered.ids e.projectedEvents).isPerm (g.projected.map Projected.Action.aid) &&
      e.events.all fun x => (g.source x.aid).any (fun s => s.event == x.term) &&
      e.projectedEvents.all fun x => (g.source x.aid).any (fun s => s.event == x.term) do
    throw (IO.userError "Event identity/reindex join")
  let some rf := Ordered.relation e "rf" | throw (IO.userError "raw RF")
  let some mo := Ordered.relation e "co" | throw (IO.userError "raw MO")
  let exact e := e.iteration == it.ordinal &&
    Ordered.ids e.events == [5,3,2,1,0] && Ordered.ids e.projectedEvents == [5,3,2,1] &&
    Ordered.relationNames e == ["po","asw","rf","co"] && Ordered.relationFamiliesOk e &&
    (Ordered.relation e "po").any (fun r => r.edges == [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)]) &&
    (Ordered.relation e "asw").any (fun r => r.edges == []) &&
    (Ordered.relation e "rf").any (fun r => r.edges == [(1,2),(3,5)]) &&
    (Ordered.relation e "co").any (fun r => r.edges == [(0,1),(0,3),(1,3)])
  unless exact e && rf.edges == [(1,2),(3,5)] && mo.edges == [(0,1),(0,3),(1,3)] do
    throw (IO.userError "raw relation order")
  unless !exact {e with iteration := e.iteration + 1} do
    throw (IO.userError "wrong iteration accepted")
  unless !exact {e with events := e.events.reverse} do
    throw (IO.userError "action permutation accepted")
  unless !exact {e with relations := e.relations.map fun rel =>
      if rel.name == "rf" then {rel with edges := rel.edges.reverse} else rel} do
    throw (IO.userError "RF permutation accepted")
  unless Ordered.projectedEqExceptObservedAddresses p p do
    throw (IO.userError "address-only semantic comparison rejected")
  let changedResult := {g with retValue := g.retValue + 1}
  unless !Ordered.executionEqExceptAddress changedResult g do
    throw (IO.userError "changed semantic field accepted")
  let brokenAddress := {g with ast := {g.ast with terms := g.ast.terms.set! 166 (.int 99)}}
  unless !Ordered.projectedEqExceptObservedAddresses {p with executions := [brokenAddress]} p do
    throw (IO.userError "broken address relationship accepted")
  let movedAddress := {g with ast := {g.ast with terms := g.ast.terms.set! 163 (.app 67 [164])}}
  unless !Ordered.projectedEqExceptObservedAddresses {p with executions := [movedAddress]} p do
    throw (IO.userError "moved address position accepted")
  unless Ordered.coCapturedJoin o p do
    throw (IO.userError "co-captured join rejected")
  let shifted := {g with ast := {g.ast with
    terms := (g.ast.terms.set! 163 (.int 7)).set! 166 (.int 10)}}
  unless Ordered.projectedEqExceptObservedAddresses {p with executions := [shifted]} p do
    throw (IO.userError "joint address shift rejected")
  let unrelated := {g with ast := {g.ast with terms := g.ast.terms.set! 32 (.int 1)}}
  unless !Ordered.projectedEqExceptObservedAddresses {p with executions := [unrelated]} p do
    throw (IO.userError "unrelated integer accepted")
