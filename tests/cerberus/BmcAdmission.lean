module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.ProjectedGuard.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton
open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (Read checkTerm readEvent valueClause evalTerm guardClause readValueName)
open GuardBinding.Semantics.Decision (lv Bounds)

private meta def fixture (suffix : String) := IO.FS.readFile
  s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

#eval show IO Unit from do
  let some a := Admission.decode (← fixture "admission") | throw (IO.userError "admission")
  let some s := a.slices.head? | throw (IO.userError "slice")
  let some e := Enumerator.decode (← fixture "enumerator") | throw (IO.userError "enum")
  let some it := e.iterations.head? | throw (IO.userError "iteration")
  let some p := Projected.decode (← fixture "projected") | throw (IO.userError "projection")
  let some g := p.executions.head? | throw (IO.userError "graph")
  let some ret := ReturnJoin.decode (← fixture "return") >>= (·.slices.head?) | throw (IO.userError "return")
  let some cat := CatSource.decode (← fixture "cat-source") | throw (IO.userError "CAT")
  let some guard := GuardBinding.decode (← fixture "guard") | throw (IO.userError "guard")
  let some bounds := TargetBounds.decode (← fixture "bounds") | throw (IO.userError "bounds")
  let some pointer := PointerSupport.decode (← fixture "pointer") | throw (IO.userError "pointer")
  let some location := SameLocation.decode (← fixture "same-loc") | throw (IO.userError "location")
  let some write := WritePayload.decode (← fixture "write-payload") | throw (IO.userError "write")
  let some rf := ExactRf.decode (← fixture "exact-rf") | throw (IO.userError "RF")
  let inp : Admission.Inputs := ⟨guard,bounds,pointer,location,write,rf,cat,ret,g⟩
  -- Take the sampled valuation directly; only the actual two Common value
  -- assertions are used for the projected read transport below.
  let some model := Admission.certifiedTable s | throw (IO.userError "admission valuation")
  let v := model.valuation.rf
  let some b := Projected.bindRead g 0 | throw (IO.userError "guard Event/SSA binding")
  let some retBind := Projected.bindRead g 1 | throw (IO.userError "result Event/SSA binding")
  have checkRead (r : Read) (binding : Projected.ReadBinding g r) : IO Unit := do
    if hs : checkTerm rf "rval" (readEvent r) (valueClause r) = true then
      if hv : evalTerm v rf "rval" (readEvent r) = some (.bool true) then
        have _transport := binding.realizes_of_clause rf v hs hv
        pure ()
      else throw (IO.userError "Common read value clause not satisfied")
    else throw (IO.userError "Common read value clause does not name that Event and SSA value")
  checkRead 0 b
  checkRead 1 retBind
  let lo := TargetBounds.low
  let hi := TargetBounds.high
  if hd : GuardBinding.Semantics.Decision.Matches guard 17 (lv (readValueName 0)) ∧
      GuardBinding.Semantics.checkHolds v.guard guard = true ∧ Bounds v.guard lo hi then
    if hr : ExactRf.Semantics.primitive v 0 = .specified 17 ∧
        checkTerm rf "rval" 2 (valueClause 0) = true ∧ evalTerm v rf "rval" 2 = some (.bool true) then
      if ha : (checkTerm rf "guard" 3 (guardClause 3) = true ∧ evalTerm v rf "guard" 3 = some (.bool true)) ∧
          (checkTerm rf "guard" 4 (guardClause 4) = true ∧ evalTerm v rf "guard" 4 = some (.bool true)) then
        have h : Projected.GuardPremises rf guard v TargetBounds.low TargetBounds.high 17 17 :=
          ⟨hd.1,(GuardBinding.Semantics.holds_iff_check _ _).2 hd.2.1,hd.2.2,
            by decide,by decide,by decide,by decide,hr.1,hr.2.1,hr.2.2,ha.1.1,ha.1.2,ha.2.1,ha.2.2⟩
        let some yes := Projected.bindEventGuard g 3 | throw (IO.userError "projected yes guard")
        let some no := Projected.bindEventGuard g 4 | throw (IO.userError "projected no guard")
        have _arms := b.activatesProjectedArms yes no h
        let swapped := {g with sources := g.sources.map fun x =>
          if x.aid == 3 then {x with guardTerm := no.source.guardTerm} else x}
        unless ExactRf.Semantics.eval v g.ast 40 yes.source.guardTerm == some (.bool true) &&
            ExactRf.Semantics.eval v g.ast 40 no.source.guardTerm == some (.bool false) &&
            (Projected.bindEventGuard swapped 3).isNone && !(checkTerm rf "guard" 3 (guardClause 4)) &&
            evalTerm {v with act := fun i => if i == 3 then false else v.act i} rf "guard" 3 == some (.bool false) do
          throw (IO.userError "Common/projected branch activation or its negative control")
      else throw (IO.userError "Common arm guard assertions")
    else throw (IO.userError "Common guard read assertion")
  else throw (IO.userError "queued guard scope and bounds")
  let eval := ExactRf.Semantics.eval v g.ast 40
  unless eval b.source.guardTerm == some (.bool true) &&
      eval b.primitive.term == some (.loadedInt (.specified 17)) &&
      eval b.payload.term == some (.loaded (.int (.specified 17))) &&
      eval retBind.primitive.term == some (.loadedInt (.specified 23)) &&
      eval retBind.payload.term == some (.loaded (.int (.specified 23))) do
    throw (IO.userError "projected terms in the shared RF valuation")
  let wrongEvent := {g with sources := g.sources.map fun x =>
    if x.aid == 2 then {x with event := retBind.source.event} else x}
  let wrongSSA := {g with sources := g.sources.map fun x =>
    if x.aid == 2 then {x with primitive := retBind.source.primitive} else x}
  unless (Projected.bindRead wrongEvent 0).isNone && (Projected.bindRead wrongSSA 0).isNone &&
      (Projected.bindRead {g with reads := g.reads.filter (·.1 != 2)} 0).isNone do
    throw (IO.userError "wrong Event, SSA register or missing readout")
  let wrongValue := {v with rval := fun i => if i == 2 then .other 0 else v.rval i}
  unless !(ExactRf.Semantics.checkTerm rf "rval" 2 (ExactRf.Semantics.valueClause 1)) &&
      ExactRf.Semantics.evalTerm wrongValue rf "rval" 2 == some (.bool false) do
    throw (IO.userError "wrong row or unsatisfied Common value clause admitted")
  let some table := Admission.check s e it inp | throw (IO.userError "shared admission")
  if ok : Admission.check s e it inp = some table then
    let some tc := TypedBranch.decode (← fixture "typed") | throw (IO.userError "typed branch")
    let .ok u := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton")
    let some em := Skeleton.decode (← fixture "provenance") | throw (IO.userError "provenance")
    let some d := Dependencies.decode (← fixture "dependencies") | throw (IO.userError "dependencies")
    let some m := MemoryAssertions.decode (← fixture "memory") | throw (IO.userError "memory")
    let some k := Skeleton.check tc ⟨20,21,6,⟨104⟩,4,4,lo,hi,some 17⟩ 22 u em |
      throw (IO.userError "typed certificate")
    let some joint := Dependencies.checkStaticActivity k d guard | throw (IO.userError "static activity")
    let some target := TargetBounds.link joint m bounds | throw (IO.userError "target bounds")
    let some same := SameLocation.link target location | throw (IO.userError "same location")
    let some ptr := PointerSupport.Semantics.attach joint same pointer | throw (IO.userError "pointer attachment")
    let some w := (WritePayload.link ptr write >>= WritePayload.Semantics.attach) |
      throw (IO.userError "write attachment")
    let some l := ExactRf.link joint m rf | throw (IO.userError "RF link")
    let some r := ExactRf.Semantics.attach l | throw (IO.userError "RF attachment")
    let some yes := Projected.bindEventGuard g 3 | throw (IO.userError "admitted yes guard")
    let some no := Projected.bindEventGuard g 4 | throw (IO.userError "admitted no guard")
    have _arms := Admission.projectedArms r ptr w target b yes no ok
  else throw (IO.userError "admission check not reproducible")
  unless (ReturnJoin.core ret).isSome &&
    ReturnJoin.eval table.valuation ret ret.original == some (.loadedInt (.specified 23)) do
    throw (IO.userError "original return in the admitted valuation")
  let some target := s.cells.find? (fun c => (s.ast.app c.term).any fun (d,_) =>
    d.name == wireName "hb!177" && match c.observed with
      | some (args,result) => args.mapM (Admission.groundValue s.ast) == some (Admission.twoEvents 1 2) &&
        Admission.groundValue s.ast result == some (.bool true)
      | _ => false) | throw (IO.userError "hb cell")
  let some falseRef := s.ast.terms.findIdx? (fun n => match n with
    | .app d [] => (s.ast.decls[d]?).any (·.op == "false") | _ => false) |
    throw (IO.userError "false value")
  let flip := {s with cells := s.cells.map fun c =>
    if c.term == target.term then {c with observed := c.observed.map (fun (args,_) => (args,falseRef))} else c}
  let some mask := Admission.certifiedTable flip | throw (IO.userError "changed CAT bit should decode")
  unless ReturnJoin.satisfied mask.valuation ret && ReturnJoin.checkReadouts mask.valuation ret &&
      Admission.agreesGraph mask g && !(CatSource.Semantics.checkHolds mask.valuation cat) &&
      (Admission.check flip e it inp).isNone do
    throw (IO.userError "preserving return 23 does not preserve the exact CAT slice")
  let missing := {s with cells := s.cells.filter (·.term != target.term)}
  let unobserved := {s with cells := s.cells.map (fun c =>
    if c.term == target.term then {c with observed := none} else c)}
  unless (Admission.check missing e it inp).isNone && (Admission.check unobserved e it inp).isNone do
    throw (IO.userError "missing relevant CAT cell")
  let conflict := Admission.Table.insert table ⟨wireName "hb!177",Admission.twoEvents 1 2⟩ (.value (.bool false))
  unless conflict.isNone do throw (IO.userError "conflicting overlap was overwritten")
  -- Change an overlapping return-side observation that does not select the
  -- in-range arm. This must fail agreement rather than overwrite the table.
  let some truth := ret.ast.terms.findIdx? (fun n => match n with
    | .app d [] => (ret.ast.decls[d]?).any (·.op == "true") | _ => false) |
    throw (IO.userError "return true value")
  let ret' := {ret with constants := ret.constants.map fun (k,v) =>
    if (ret.ast.app k).any (fun (d,_) => d.name == wireName GuardBinding.Semantics.Decision.unsignedName)
    then (k,truth) else (k,v)}
  unless ReturnJoin.satisfied table.valuation ret' &&
      (Admission.check s e it {inp with ret := ret'}).isNone do
    throw (IO.userError "mismatched sidecar observation was not rejected")
