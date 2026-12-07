module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Reader.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.EcoProjection.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton

private meta def fixture (suffix : String) := IO.FS.readFile
  s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

#eval show IO Unit from do
  let some a := Admission.decode (← fixture "eco-admission") | throw (IO.userError "admission")
  let some s := a.slices.head? | throw (IO.userError "slice")
  let some e := Enumerator.decode (← fixture "eco-enumerator") | throw (IO.userError "enum")
  let some it := e.iterations.head? | throw (IO.userError "iteration")
  let some p := Projected.decode (← fixture "eco-projected") | throw (IO.userError "projection")
  let some g := p.executions.head? | throw (IO.userError "graph")
  let some ret := ReturnJoin.decode (← fixture "eco-return") >>= (·.slices.head?) |
    throw (IO.userError "return")
  let some cat := CatSource.decode (← fixture "cat-source") | throw (IO.userError "selected CAT")
  let some full := CatSource.decode (← fixture "eco-rows") | throw (IO.userError "expanded CAT")
  let some guard := GuardBinding.decode (← fixture "guard") | throw (IO.userError "guard")
  let some bounds := TargetBounds.decode (← fixture "bounds") | throw (IO.userError "bounds")
  let some pointer := PointerSupport.decode (← fixture "pointer") | throw (IO.userError "pointer")
  let some location := SameLocation.decode (← fixture "same-loc") | throw (IO.userError "location")
  let some write := WritePayload.decode (← fixture "write-payload") | throw (IO.userError "write")
  let some rf := ExactRf.decode (← fixture "exact-rf") | throw (IO.userError "RF")
  let inp : Admission.Inputs := ⟨guard,bounds,pointer,location,write,rf,cat,ret,g⟩
  let some tc := TypedBranch.decode (← fixture "typed") | throw (IO.userError "typed branch")
  let .ok u := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton")
  let some em := Skeleton.decode (← fixture "provenance") | throw (IO.userError "provenance")
  let some d := Dependencies.decode (← fixture "dependencies") | throw (IO.userError "dependencies")
  let some m := MemoryAssertions.decode (← fixture "memory") | throw (IO.userError "memory")
  let some k := Skeleton.check tc ⟨20,21,6,⟨104⟩,4,4,TargetBounds.low,TargetBounds.high,some 17⟩ 22 u em |
    throw (IO.userError "typed certificate")
  let some joint := Dependencies.checkStaticActivity k d guard | throw (IO.userError "static activity")
  let some l := Admission.linkReader (i := inp) joint m | throw (IO.userError "reader links")
  let check := fun capture iter => Admission.EcoProjection.check l.exactLink capture e iter s inp
  unless check full it do throw (IO.userError "strict installed eco projection")
  let missing := {full with entries := full.entries.filter (fun x =>
    !(x.key == "eco" && x.fromAid == 2 && x.toAid == 3))}
  let some forward := full.find "rf-map" 1 2 | throw (IO.userError "forward rf map")
  let some backward := full.find "rf-map" 2 1 | throw (IO.userError "backward rf map")
  let reversed := {full with entries := full.entries.map fun x =>
    if x.key == "rf-map" && x.fromAid == 1 && x.toAid == 2 then {x with term := backward.term}
    else if x.key == "rf-map" && x.fromAid == 2 && x.toAid == 1 then {x with term := forward.term}
    else x}
  unless !check missing it && !check reversed it && !check full {it with ordinal := 1} do
    throw (IO.userError "missing eco, reversed rf, or wrong iteration accepted")
