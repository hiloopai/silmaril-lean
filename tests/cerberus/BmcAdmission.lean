module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Reader.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Occurrence.Queue.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.BlockFootprint.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton
open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (Read checkTerm readEvent valueClause evalTerm guardClause readValueName)
open GuardBinding.Semantics.Decision (lv Bounds testedValue tested)

private meta def fixture (suffix : String) := IO.FS.readFile
  s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

#eval show IO Unit from do
  let some a := Admission.decode (← fixture "admission") | throw (IO.userError "admission")
  let some s := a.slices.head? | throw (IO.userError "slice")
  let some e := Enumerator.decode (← fixture "enumerator") | throw (IO.userError "enum")
  let some ⟨it, hit⟩ := e.iterations.head?.attach | throw (IO.userError "iteration")
  let some p := Projected.decode (← fixture "projected") | throw (IO.userError "projection")
  let some ⟨g, hg⟩ := p.executions.head?.attach | throw (IO.userError "graph")
  let some ret := ReturnJoin.decode (← fixture "return") >>= (·.slices.head?) | throw (IO.userError "return")
  let some cat := CatSource.decode (← fixture "cat-source") | throw (IO.userError "CAT")
  let some guard := GuardBinding.decode (← fixture "guard") | throw (IO.userError "guard")
  let some bounds := TargetBounds.decode (← fixture "bounds") | throw (IO.userError "bounds")
  let some pointer := PointerSupport.decode (← fixture "pointer") | throw (IO.userError "pointer")
  let some location := SameLocation.decode (← fixture "same-loc") | throw (IO.userError "location")
  let some write := WritePayload.decode (← fixture "write-payload") | throw (IO.userError "write")
  let some rf := ExactRf.decode (← fixture "exact-rf") | throw (IO.userError "RF")
  let inp : Admission.Inputs := ⟨guard,bounds,pointer,location,write,rf,cat,ret,g⟩
  let some ⟨table, ok⟩ := (Admission.check s e it inp).attach | throw (IO.userError "shared admission")
  have _sameTable := Admission.table_of_check ok
  -- The pointwise checks below and the linked composition use the same table.
  let v := table.valuation.rf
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
  let some tc := TypedBranch.decode (← fixture "typed") | throw (IO.userError "typed branch")
  let .ok u := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton")
  let some em := Skeleton.decode (← fixture "provenance") | throw (IO.userError "provenance")
  let some d := Dependencies.decode (← fixture "dependencies") | throw (IO.userError "dependencies")
  let some m := MemoryAssertions.decode (← fixture "memory") | throw (IO.userError "memory")
  let some k := Skeleton.check tc ⟨20,21,6,⟨104⟩,4,4,lo,hi,some 17⟩ 22 u em |
    throw (IO.userError "typed certificate")
  -- The blocker checker takes the supplied table; `ok` above ties this
  -- particular table to the receipt's successful Admission.check.
  let some block := Admission.BlockFootprint.check k table e it g |
    throw (IO.userError "evaluated installed blocker / Lean footprint")
  let fp := Admission.BlockFootprint.leanFootprint k block.values block.choices
  unless fp.guardTrue.isPerm [20,21,22,23,25] && fp.rfTrue.isPerm [(21,22),(23,25)] &&
      fp.coTrue.isPerm [(20,21),(20,23),(21,23)] do
    throw (IO.userError "footprint did not preserve the renamed initial co edges")
  -- The omitted guard is not a negative literal. Turning it on leaves the
  -- positive conjunction true but breaks the receipt-to-typed candidate join.
  let stale := table.map fun (key,value) =>
    if key.name == wireName "guard!162" && key.args == Admission.eventVec 4 then
      (key, Admission.Observation.value (.bool true)) else (key,value)
  unless Admission.strict stale e.ast it.blockInput.term == some (.bool true) &&
      (Admission.BlockFootprint.check k stale e it g).isNone do
    throw (IO.userError "stale omitted guard was accepted as the same typed readout")
  let some joint := Dependencies.checkStaticActivity k d guard | throw (IO.userError "static activity")
  let some linked := Admission.linkReader (i := inp) joint m | throw (IO.userError "reader links")
  let generated := linked.guardRval.expected
  -- The installed capture uses parse-from-model, so the three dependency
  -- blocks precede Common. Resolve the derived index in this actual iteration.
  let installedAt (rows : List Branch.SkeletonV1.Row) : Bool := ((do
    let slot ← ExactRf.CommonQueue.rvalSlot true rows generated.aid
    let within := e.memory.queuePrefix + slot
    let absolute := e.memory.start + within
    let observed ← Admission.atSlot s absolute
    let installed ← e.slots[absolute]?
    return observed.within == within && observed.role == "memory" &&
      it.beforeBlock[absolute]? == some installed.root &&
      ExactRf.matchesTree s.ast 40 observed.term generated.root) : Option Bool).getD false
  unless installedAt u.rows && !installedAt u.rows.reverse &&
      ExactRf.CommonQueue.rvalSlot true u.rows generated.aid == some linked.guardRval.assertion.genericSlot do
    throw (IO.userError "derived Common rval position or reordered-read control")
  let some other := ExactRf.Semantics.term rf "rval" 5 | throw (IO.userError "result root")
  let wrongRoot := {rf with ast := {rf.ast with groups := rf.ast.groups.map fun (group, entries) =>
    (group, if group == "rval" then entries.map fun x =>
      if x.aid == generated.aid then {x with term := other} else x else entries)}}
  let some otherRow := rf.ast.rows.find? (·.aid == 5) | throw (IO.userError "result row")
  let wrongSSA := {rf with ast := {rf.ast with rows := rf.ast.rows.map fun x =>
    if x.aid == generated.aid then {x with value := otherRow.value} else x}}
  unless generated.aid == 2 && wireName generated.ssa == wireName (readValueName 0) &&
      (ExactRf.attachGuardRval joint.link wrongRoot).isNone &&
      (ExactRf.attachGuardRval joint.link wrongSSA).isNone do
    throw (IO.userError "occurrence-derived rval or its negative controls")
  -- Remove the converter constants from the seed. Selection below uses only
  -- the existing CAT/RF/PNVI/source premises, not the old admitted return.
  let localNames := [ReturnJoin.retName, ReturnJoin.inputName, ReturnJoin.nName,
    ReturnJoin.dName true, ReturnJoin.dName false, ReturnJoin.rName true, ReturnJoin.rName false].map wireName
  let sourceCells := s.cells.filter fun c => !(s.ast.app c.term).any (fun (d,_) => localNames.contains d.name)
  let some sourceTable := sourceCells.foldlM (Admission.Table.addCell s.ast) [] |
    throw (IO.userError "non-return table")
  let base := sourceTable.valuation
  let b := base.rf
  let locOk := location.entries.all fun q =>
    (SameLocation.formula location.ast 8 q.term).map (SameLocation.Formula.eval b.pnvi.location) == some true
  if h : (CatSource.Semantics.checkHolds base cat && decide (ExactRf.Semantics.Holds b rf) &&
      decide (PointerSupport.Semantics.Holds b.pnvi pointer) && decide (WritePayload.Semantics.Holds b.write write) &&
      locOk && decide (GuardBinding.Semantics.observe b.guard bounds.min.term = some (.bool true)) &&
      decide (GuardBinding.Semantics.observe b.guard bounds.max.term = some (.bool true)) &&
      GuardBinding.Semantics.checkHolds b.guard guard) = true then
    have chosen : CatSource.Semantics.Selected base := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨ch, rh⟩, ph⟩, wh⟩, lh⟩, low⟩, high⟩, gh⟩ := h
      have loc : SameLocation.Holds b.pnvi.location location := by
        intro q mem
        simpa using List.all_eq_true.mp lh q mem
      exact CatSource.Semantics.selected linked.cat linked.rf linked.pointer linked.write linked.target
        base ((CatSource.Semantics.holds_iff_check ..).2 ch) rh ph wh loc ⟨low,high⟩
        ((GuardBinding.Semantics.holds_iff_check ..).2 gh) linked.compare
    let receipt := {ret with constants := [], extracted := ret.original, primitiveValue := ret.original}
    let a := ReturnJoin.Prefix.arithmetic base 23
    if checked : ReturnJoin.Prefix.check base receipt e it g 23 a = true then
      let w := ReturnJoin.Prefix.extend base 23 a
      if hs : Admission.StoreBinds.check w s e it write = true then
        let some source := WritePayload.link linked.pointer write | throw (IO.userError "store source attachment")
        if hd : Admission.DecisionBinds.check w s e it guard = true then
          have _joint := Admission.DecisionBinds.joint_of_selected joint.link source
            base s receipt e it g a chosen checked hs hd
          let some support := Admission.atSlot s 132 | throw (IO.userError "installed sequence support")
          let swappedDecision := {s with slots := s.slots.map fun q =>
            if q.index == 135 then {q with term := support.term} else q}
          unless Admission.StoreBinds.eval w s support.term == some (.bool true) &&
              !Admission.DecisionBinds.check w swappedDecision e it guard do
            throw (IO.userError "decision attachment accepted a different true root")
          let g0 := base.rf.guard
          let changedInt (k : String) := if k == wireName testedValue then 1 else g0.int k
          let changedLoaded (k : String) := if k == wireName tested then .specified 1 else g0.loaded k
          let withGuard (gv : GuardBinding.Semantics.Valuation) :=
            {base with rf := {base.rf with write := {base.rf.write with pnvi := {base.rf.pnvi with guard := gv}}}}
          let changed := withGuard {g0 with int := changedInt}
          let coherent := withGuard {g0 with int := changedInt, loaded := changedLoaded}
          let coherentW := ReturnJoin.Prefix.extend coherent 23 a
          let intOnlyW := ReturnJoin.Prefix.extend changed 23 a
          let atRoot (v : ReturnJoin.Valuation) (i : Nat) :=
            (Admission.atSlot s i).bind fun q => Admission.StoreBinds.eval v s q.term
          unless atRoot intOnlyW 135 == some (.bool false) &&
              ReturnJoin.eval intOnlyW receipt receipt.original == some (.loadedInt (.specified 23)) &&
              atRoot coherentW 132 == some (.bool true) && atRoot coherentW 134 == some (.bool true) &&
              atRoot coherentW 135 == some (.bool false) &&
              ReturnJoin.Prefix.check coherent receipt e it g 23 a &&
              ReturnJoin.eval coherentW receipt receipt.original == some (.loadedInt (.specified 23)) &&
              !Admission.DecisionBinds.check coherentW s e it guard do
            throw (IO.userError "changed tested integer did not falsify the installed decision")
        else throw (IO.userError "decision producer roots in the return-prefix valuation")
        let some yes := Admission.atSlot s 130 | throw (IO.userError "installed yes producer")
        let some no := Admission.atSlot s 115 | throw (IO.userError "installed no producer")
        let pnvi := base.rf.pnvi
        let movePointer (k : String) :=
          let ptr := pnvi.pointer k
          if k == wireName "_502_546!107" then {ptr with index := ptr.index + 1} else ptr
        let moved := {pnvi with pointer := movePointer}
        let movedBase := {base with rf := {base.rf with write := {base.rf.write with pnvi := moved}}}
        let movedW := ReturnJoin.Prefix.extend movedBase 23 a
        let swapped := {s with slots := s.slots.map fun q =>
          if q.index == yes.index then {q with term := no.term} else q}
        unless ReturnJoin.Prefix.check movedBase receipt e it g 23 a &&
            ReturnJoin.eval movedW receipt receipt.original == some (.loadedInt (.specified 23)) &&
            Admission.StoreBinds.eval movedW s yes.term == some (.bool false) &&
            !Admission.StoreBinds.check movedW s e it write &&
            Admission.StoreBinds.eval w s no.term == some (.bool true) &&
            !Admission.StoreBinds.check w swapped e it write do
          throw (IO.userError "store attachment accepted a moved pointer or substituted true root")
      else throw (IO.userError "store producer roots in the return-prefix valuation")
      let bad := {a with signedRemainder := a.signedRemainder + 1}
      let changed := ReturnJoin.Prefix.extend base 23 bad
      unless ReturnJoin.satisfied changed receipt &&
        ReturnJoin.eval changed receipt receipt.original == some (.loadedInt (.specified 23)) &&
        !ReturnJoin.Prefix.check base receipt e it g 23 bad do
        throw (IO.userError "altered in-range converter intermediate was not detected")
    else throw (IO.userError "return prefix did not replay without readouts")
  else throw (IO.userError "non-return source premises after removing converter constants")
  if projection : Projected.check p e cat d u = true then
    have pair : (g,it) ∈ p.executions.zip e.iterations := by
      obtain ⟨gs, hgs⟩ := List.head?_eq_some_iff.mp hg
      obtain ⟨its, hits⟩ := List.head?_eq_some_iff.mp hit
      simp [hgs, hits]
    have _reader := linked.result ok projection pair
  else throw (IO.userError "projection of the admitted iteration")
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
