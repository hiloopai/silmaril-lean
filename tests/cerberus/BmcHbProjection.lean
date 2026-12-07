module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Reader.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton

private meta def fixture (suffix : String) := IO.FS.readFile
  s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

#eval show IO Unit from do
  let some a := Admission.decode (← fixture "hb-projection-admission") | throw (IO.userError "admission")
  let some s := a.slices.head? | throw (IO.userError "slice")
  let some e := Enumerator.decode (← fixture "hb-projection-enumerator") | throw (IO.userError "enum")
  let some it := e.iterations.head? | throw (IO.userError "iteration")
  let some p := Projected.decode (← fixture "hb-projection-projected") | throw (IO.userError "projection")
  let some g := p.executions.head? | throw (IO.userError "graph")
  let some ret := ReturnJoin.decode (← fixture "hb-projection-return") >>= (·.slices.head?) |
    throw (IO.userError "return")
  let some cat := CatSource.decode (← fixture "cat-source") | throw (IO.userError "selected CAT")
  let some full := CatSource.decode (← fixture "hb-rows") | throw (IO.userError "expanded CAT")
  let some guard := GuardBinding.decode (← fixture "guard") | throw (IO.userError "guard")
  let some bounds := TargetBounds.decode (← fixture "bounds") | throw (IO.userError "bounds")
  let some pointer := PointerSupport.decode (← fixture "pointer") | throw (IO.userError "pointer")
  let some location := SameLocation.decode (← fixture "same-loc") | throw (IO.userError "location")
  let some write := WritePayload.decode (← fixture "write-payload") | throw (IO.userError "write")
  let some rf := ExactRf.decode (← fixture "exact-rf") | throw (IO.userError "RF")
  let inp : Admission.Inputs := ⟨guard,bounds,pointer,location,write,rf,cat,ret,g⟩
  let some table := Admission.check s e it inp | throw (IO.userError "same-iteration base admission")
  let some tc := TypedBranch.decode (← fixture "typed") | throw (IO.userError "typed branch")
  let .ok u := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton")
  let some em := Skeleton.decode (← fixture "provenance") | throw (IO.userError "provenance")
  let some d := Dependencies.decode (← fixture "dependencies") | throw (IO.userError "dependencies")
  let some m := MemoryAssertions.decode (← fixture "memory") | throw (IO.userError "memory")
  let some k := Skeleton.check tc ⟨20,21,6,⟨104⟩,4,4,TargetBounds.low,TargetBounds.high,some 17⟩ 22 u em |
    throw (IO.userError "typed certificate")
  let some joint := Dependencies.checkStaticActivity k d guard | throw (IO.userError "static activity")
  let some l := Admission.linkReader (i := inp) joint m | throw (IO.userError "reader links")
  let text ← IO.FS.readFile "tests/cerberus/fixtures/global-reader-branch-hb-projection-v1.txt"
  let some r := Admission.HbProjection.decode text | throw (IO.userError "strict readout")
  let check := fun obs => Admission.HbProjection.check l.exactLink full e it s inp table obs id
  if ok : check r = true then
    have _activePairs (a b : Fin Branch.Rows) (ha : r.active a = true) (hb : r.active b = true) :=
      Admission.HbProjection.closure_of_check l.exactLink full e it s inp table r id ok a b ha hb
    unless r.rows.length == 100 && r.guards.lookup 4 == some false && r.hb 0 1 && !(r.hb 2 0) do
      throw (IO.userError "wrong exact model cells")
  else throw (IO.userError "strict installed hb projection")
  let missing := {r with rows := r.rows.filter (fun q => q.ends != ("hb",0,1))}
  let wrongSlot := {r with rows := r.rows.map (fun q =>
    if q.ends == ("hb",0,1) then {q with ordinal := q.ordinal + 1} else q)}
  let flipped := {r with rows := r.rows.map (fun q =>
    if q.ends == ("hb",0,1) then {q with bit := !q.bit} else q)}
  let missingGuard := {r with guards := r.guards.filter (·.1 != 4)}
  -- Keep the table and the printed true root status unchanged when replacing `hb(0,1)`.
  unless !check missing && !check missingGuard && !check {r with iteration := 1} &&
      !check wrongSlot && !check flipped &&
      (Admission.HbProjection.decode (text.replace "true true" "unassigned true")).isNone do
    throw (IO.userError "missing, wrong-iteration, wrong-slot, flipped, or unassigned read accepted")
  let some po := g.relation "core" (GuardBinding.Semantics.Decision.wireName "po") |
    throw (IO.userError "missing po fixture grid")
  let shortPo := {po with cells := po.cells.filter (fun cell => cell.ends != (0,0))}
  let shortGraph := {g with relations := g.relations.map (fun q => if q.keys == po.keys then shortPo else q)}
  unless !(Admission.HbProjection.check l.exactLink full e it s {inp with graph := shortGraph} table r id) do
    throw (IO.userError "incomplete active po grid accepted")
