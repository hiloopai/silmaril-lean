module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Reader.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection.Thms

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
  let some table := Admission.check s e it inp | throw (IO.userError "admission table")
  let text ← IO.FS.readFile "tests/cerberus/fixtures/global-reader-branch-eco-hb-v1.txt"
  let some r := Admission.HbProjection.decode text | throw (IO.userError "same ECO checkpoint HB")
  let some ⟨q, built⟩ := (Admission.CohProjection.prepare full g table r).attach |
    throw (IO.userError "prepare source bindings")
  let check := Admission.CohProjection.check l.exactLink full e it s inp table
  if ok : check r = true then
    have _coh := Admission.CohProjection.coherence_of_check l.exactLink full e it s inp table r q built ok
    have _bindings := Admission.CohProjection.cells_of_check l.exactLink full e it s inp table r q built ok
    have _closure := Admission.CohProjection.closure_of_check l.exactLink full e it s inp table r q built ok
    pure ()
  else throw (IO.userError "same-receipt coherence")
  let changed := {r with rows := r.rows.map fun row =>
    if row.ends == ("hb",0,1) then {row with bit := !row.bit} else row}
  let falseCoh := {q with roots := fun a => a != 3 && q.roots a}
  let changedEco := {q with eco := fun a b => if a == 1 && b == 2 then !q.eco a b else q.eco a b}
  unless !check changed && !check {r with iteration := 1} && !falseCoh.check && !changedEco.check do
    throw (IO.userError "flipped hb/eco/diagonal or wrong iteration accepted")
  -- Substitute the true Event 2 root at Event 0's actual solver ordinal.
  -- Keep the queue, structural CAT capture, and ground table unchanged.
  let diagonal (aid : Nat) : Option Admission.Slot := do
    let x ← e.memory.cat.find? (fun (x : Enumerator.CatSlot) =>
      x.key == "coh" && x.fromAid == aid && x.toAid == aid)
    Admission.atSlot s x.ordinal
  let some a := diagonal 0 | throw (IO.userError "Event 0 coherence slot")
  let some b := diagonal 2 | throw (IO.userError "Event 2 coherence slot")
  unless a.term != b.term && Admission.strict table s.ast a.term == some (.bool true) &&
      Admission.strict table s.ast b.term == some (.bool true) do
    throw (IO.userError "expected distinct true coherence roots")
  let wrongRoot := {s with slots := s.slots.map fun x =>
    if x.index == a.index then {x with term := b.term} else x}
  unless (Admission.check wrongRoot e it inp).any (· == table) do
    throw (IO.userError "diagonal control changed base admission")
  if Admission.CohProjection.check l.exactLink full e it wrongRoot inp table r then
    throw (IO.userError "true but wrong coherence root accepted at the installed ordinal")
