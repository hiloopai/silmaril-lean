module
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.BlockFootprint.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Thms
open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton
open Silmaril.Cerberus.Bmc
open Cat ConcreteRC11 GenericExtraction Preexec PreexecCat
open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (readValueName)
private meta def fixture (suffix : String) := IO.FS.readFile s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"
private meta def strictDecode {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
    (k : Skeleton.Certificate tc o first u es) (t : Admission.Table) : Option (Branch.ReadValues × WitnessSmt.Choices Branch.Rows) := do
  let (values, masked) ← Admission.BlockFootprint.decode k t
  let oldId (a : Fin Branch.Rows) := ((Skeleton.idMap k.bindings).find? (·.2 == PreexecCat.actionId k.shape.preexec a)).map Prod.fst
  let clocks ← (List.ofFn (n := Branch.Rows) fun a => do
    let uid ← oldId a
    let .int z ← t.get (wireName "co_clk!153") (Admission.eventVec uid) | none
    return z).mapM id
  if h : clocks.length = Branch.Rows then
    return (values, {masked with clock := fun a => clocks.get ⟨a.val, by omega⟩})
  else none
#eval show IO Unit from do
  let some a := Admission.decode (← fixture "admission") | throw (IO.userError "admission")
  let some s := a.slices.head? | throw (IO.userError "slice")
  let some e := Enumerator.decode (← fixture "enumerator") | throw (IO.userError "enumerator")
  let some it := e.iterations.head? | throw (IO.userError "iteration")
  let some p := Projected.decode (← fixture "projected") | throw (IO.userError "projected")
  let some g := p.executions.head? | throw (IO.userError "graph")
  let some ret := ReturnJoin.decode (← fixture "return") >>= (·.slices.head?) | throw (IO.userError "return")
  let some cat := CatSource.decode (← fixture "cat-source") | throw (IO.userError "cat")
  let some guard := GuardBinding.decode (← fixture "guard") | throw (IO.userError "guard")
  let some bounds := TargetBounds.decode (← fixture "bounds") | throw (IO.userError "bounds")
  let some pointer := PointerSupport.decode (← fixture "pointer") | throw (IO.userError "pointer")
  let some location := SameLocation.decode (← fixture "same-loc") | throw (IO.userError "same-loc")
  let some write := WritePayload.decode (← fixture "write-payload") | throw (IO.userError "write")
  let some rf := ExactRf.decode (← fixture "exact-rf") | throw (IO.userError "rf")
  let inp : Admission.Inputs := ⟨guard,bounds,pointer,location,write,rf,cat,ret,g⟩
  let some ⟨table, _ok⟩ := (Admission.check s e it inp).attach | throw (IO.userError "Admission.check")
  let some tc := TypedBranch.decode (← fixture "typed") | throw (IO.userError "typed")
  let .ok u := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton")
  let some em := Skeleton.decode (← fixture "provenance") | throw (IO.userError "provenance")
  let lo := TargetBounds.low
  let hi := TargetBounds.high
  let some k := Skeleton.check tc ⟨20,21,6,⟨104⟩,4,4,lo,hi,some 17⟩ 22 u em | throw (IO.userError "typed certificate")
  let some _block := Admission.BlockFootprint.check k table e it g | throw (IO.userError "BlockFootprint.check")
  let some ⟨values,choices⟩ := strictDecode k table | throw (IO.userError "strict co_clk decode")
  let candidate := k.shape.candidate 0 values choices
  unless candidate.checkPartition k.shape.preexec = true do throw (IO.userError "partition")
  unless BaseWitness.checkPreexec k.shape.preexec values candidate.witness = true do throw (IO.userError "witness")
  IO.println "strict candidate passed partition/witness, entering cached ConcreteRC11.runWith"
  let result := ConcreteRC11.runWith k.shape.preexec values candidate false (Cat.Cached.run · Cat.RC11.program)
  match result with
  | .error err => throw (IO.userError s!"ConcreteRC11.run error {repr err}")
  | .ok (.partitionMismatch) => throw (IO.userError "ConcreteRC11 partition mismatch")
  | .ok (.witnessRejected) => throw (IO.userError "ConcreteRC11 witness rejected")
  | .ok (.checked _report) =>
    IO.println "cached ConcreteRC11 checked report accepted, entering cached extraction"
    match GenericExtraction.Cached.extract k.shape.preexec values candidate false with
    | .ok (.execution view) =>
      unless view.preexec.actions.length == 4 && view.witness.rf == [(21,22),(23,25)] &&
          view.witness.mo == [(21,23)] && view.raceFree do
        throw (IO.userError "cached extraction output changed")
      IO.println "extracted exact actions=4 rf=2 co=1 raceFree=true"
      IO.println s!"rf={choices.rf 0},{choices.rf 1},{choices.rf 2},{choices.rf 3},{choices.rf 4},{choices.rf 5}; clock={choices.clock 0},{choices.clock 1},{choices.clock 2},{choices.clock 3},{choices.clock 4},{choices.clock 5}"
      let badRf := {choices with rf := fun a => if a == 2 then 4 else choices.rf a}
      let badClock := {choices with clock := fun a => if a == 3 then 0 else choices.clock a}
      let badRfRun := ConcreteRC11.runWith k.shape.preexec values (k.shape.candidate 0 values badRf)
        false (Cat.Cached.run · Cat.RC11.program)
      let badClockRun := ConcreteRC11.runWith k.shape.preexec values (k.shape.candidate 0 values badClock)
        false (Cat.Cached.run · Cat.RC11.program)
      unless match badRfRun with | .ok .witnessRejected => true | _ => false do
        throw (IO.userError "negative control: changed RF was accepted")
      unless match badClockRun with | .ok .witnessRejected => true | _ => false do
        throw (IO.userError "negative control: changed clock was accepted")
    | _ => throw (IO.userError "extraction rejected candidate")
