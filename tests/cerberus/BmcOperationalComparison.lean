module

meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.RfWindow.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.OrderWindow.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonTid.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.CommonCo.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Mo.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Fr.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PscDependencies.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Complete.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Transport.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Comparison.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.RankedCut.Replay.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Execution.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Suffix.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Ranked.Replay.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Execution.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Replay.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Location.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.ReadFrom.Reflection.Thms
meta import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Registration.Generated.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Control.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Memory.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Inline.Defs
meta import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
meta import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
meta import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
meta import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms
meta import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
meta import Silmaril.Cerberus.Codec.WellFormed.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Reader.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection.Transport.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.RC11.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Reindex.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.EventProjection.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Thms

-- Audit the public receipt theorem transitively; a textual layout check is not this gate.
open Lean Elab Command in
run_cmd do
  let root := `Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction.joint_of_build
  unless ((← getEnv).setExporting false).contains root do
    throwError "Missing receipt theorem {root}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in ← collectAxioms root do
    unless allowed.contains ax do throwError "{root} transitively uses {ax}"
  logInfo m!"Checked transitive axiom allowlist for {root}"

#print axioms Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction.joint_of_build

open Silmaril.Cerberus Bmc.GlobalScalarInit
open TypedBranch.Skeleton
open TypedBranch.Initialized (Prepared)
open TypedBranch.Initialized.RankedCut
open Silmaril.Cerberus.Bmc
open TypedBranch.GuardBinding.Semantics.Decision (wireName)
open TypedBranch.Prefixed.Chain.Producer.ReaderFrame
  (Local checkTruthTaint checkStoreArmTaint checkReturnTaint checkComparisonTaint)

private meta def fixture (suffix : String) := IO.FS.readFile
  s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

private meta def sortKey (a : MemoryAssertions.Capture) : Nat → Nat → String
  | 0, _ => "?"
  | n+1, i => match a.sorts[i]? with
    | some .bool => "Bool"
    | some .int => "Int"
    | some (.datatype name) => name
    | some (.array dom ran) => s!"Array({sortKey a n dom},{sortKey a n ran})"
    | none => "?"

private meta def declarations (a : MemoryAssertions.Capture) : Nat → Nat → List (String × List String × String)
  | 0, _ => []
  | n+1, i => match a.app i with
    | some (d, args) =>
      let children := args.flatMap (declarations a n)
      if d.op == "uninterpreted" then
        (d.name, d.domain.map (sortKey a 8), sortKey a 8 d.range) :: children
      else children
    | none => []

open Admission.SharedAlgebra in
private meta def checkCommonControls (scalar : ReturnJoin.Valuation)
    (extension : Admission.OrdinaryVerdicts.Reverse.Extension) (inputs : Admission.Inputs)
    (prior : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : IO Unit := do
  let admission := prior.scalar
  let roots := CommonWindow.roots inputs
  unless roots.all (fun r => (en.slots[r.ordinal]?).any (fun q =>
      !(en.typedRefs.any (·.identity == q.root)))) do
    throw (IO.userError "Common capture now has direct typed Enumerator referents")
  let normal := CommonWindow.location scalar extension
  let wrongActive := {extension with loc := fun a b => if a == 1 && b == 3 then !(normal a b) else normal a b}
  let rowOnly := {extension with loc := fun a b => if a == 4 then normal a b else extension.loc a b}
  let colOnly := {extension with loc := fun a b => if b == 4 then normal a b else extension.loc a b}
  let locOk := CommonWindow.checkLocation scalar extension
  unless extension.loc 4 3 && !normal 4 3 && !normal 3 4 &&
      !locOk (apply scalar wrongActive) && !locOk (apply scalar rowOnly) && !locOk (apply scalar colOnly) do
    throw (IO.userError "Common location control accepted active-row change or missing E4 direction")
  let some first := roots.find? (·.ordinal == 435) | throw (IO.userError "missing Common ordinal 435")
  let before := merge (apply scalar extension) (CommonWindow.addressLeaves scalar)
  unless ExactRf.Semantics.evalWith before first.ast 56 first.term == some (.bool false) do
    throw (IO.userError "ordinal 435 no longer witnesses the original location conflict")
  let some other := Admission.atSlot admission 436 | throw (IO.userError "missing Common attachment control")
  let changed := {admission with slots := admission.slots.map fun q =>
    if q.index == 435 then {q with term := other.term} else q}
  let some slot := en.slots[435]? | throw (IO.userError "missing Common queue occurrence")
  -- Give the slot an optional but deliberately wrong typed referent. Test
  -- attachment only, not acceptance of this synthetic Enumerator capture.
  let wrongRef := {en with ret := {en.ret with expression := {en.ret.expression with identity := slot.root}}}
  unless !CommonWindow.attached changed en it first && !CommonWindow.attached admission wrongRef it first do
    throw (IO.userError "Common slot accepted a different typed root")
  let some nonReturn := prior.ret.slots.head? | throw (IO.userError "missing return control root")
  let wrongReturn := {prior with ret := {prior.ret with original := nonReturn.installed}}
  unless !CommonWindow.replays (CommonWindow.apply scalar extension) wrongReturn do
    throw (IO.userError "Common preservation accepted a different original return")

open Admission.SharedAlgebra in
private meta def checkBindSupportControls (a : Algebra) (src : Admission.Inputs)
    (p : CommonWindow.Prior) (en : Enumerator.Capture) (it : Enumerator.Iteration) : IO Unit := do
  let s := p.scalar
  let producers := BindSupport.producers src
  unless producers.all (fun r => (en.slots[r.ordinal]?).any (fun q =>
      !(en.typedRefs.any (·.identity == q.root)))) do
    throw (IO.userError "BindLet support capture now has direct typed Enumerator referents")
  for (i,j) in [(136,137),(172,173)] do
    let some r := producers.find? (·.ordinal == i) | throw (IO.userError "missing BindLet producer control")
    let some q := Admission.atSlot s i | throw (IO.userError "missing BindLet slot control")
    let some other := Admission.atSlot s j | throw (IO.userError "missing alternate BindLet root")
    let replacement := {q with term := other.term}
    unless q.term != other.term && ExactRf.Semantics.evalWith a s.ast 56 other.term == some (.bool true) &&
        !BindSupport.attached s src en it r replacement do
      throw (IO.userError s!"BindLet slot {i} accepted a distinct true tree")
  let some other := p.ret.slots.find? (·.absolute == 100) | throw (IO.userError "missing overlap control")
  let slots := p.ret.slots.map fun q => if q.absolute == 99 then {q with installed := other.installed} else q
  unless !BindSupport.indexed src {p with ret := {p.ret with slots}} do
    throw (IO.userError "duplicated ordinal 99 accepted an unequal prefix tree")

open Admission.SharedAlgebra in
private meta def checkPnviSeven {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
    {u : TypedBranch.Skeleton.Upstream} {es : List TypedBranch.Skeleton.Emission}
    {k : TypedBranch.Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    (a : Algebra) (src : Admission.Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (old : BindTail.Holds a k d src p en it) : IO Unit := do
  let some m := en.pnvi | throw (IO.userError "missing PNVI metadata")
  let some base := PnviSeven.baseIndex a | throw (IO.userError "missing named base denotation")
  let extended := PnviSeven.apply a base m
  if prior : (PnviSeven.indexed src p en it && PnviSeven.replays extended src p en) = true then
    if pk : PnviSeven.check a k.bindings p en it base m = true then
      have h := Bool.and_eq_true_iff.mp prior
      have _joint := PnviSeven.joint old h.1 h.2 pk
      let wire := TypedBranch.GuardBinding.Semantics.Decision.wireName
      let wrong : Algebra := fun op name sort args =>
        if op == "uninterpreted" && name == wire PnviSeven.multiplierName && sort == .int && args.isEmpty
        then some (.int 0) else extended op name sort args
      let some align := m.roots[4]? | throw (IO.userError "missing trailer alignment")
      let some positive := m.roots[5]? | throw (IO.userError "missing trailer positivity")
      let some pattern := (PnviSeven.formulas m)[4]? | throw (IO.userError "missing alignment pattern")
      unless PnviSeven.witness base m == 20540 &&
          ExactRf.Semantics.evalWith wrong en.ast 56 align.term == some (.bool false) &&
          ExactRf.Semantics.evalWith wrong en.ast 56 positive.term == some (.bool false) &&
          ExactRf.Semantics.evalWith extended en.ast 56 positive.term == some (.bool true) &&
          !PnviSeven.attached p en it 1312 {align with term := positive.term} pattern &&
          !PnviSeven.check a k.bindings p en it (base+4) m &&
          !PnviSeven.checkMetadata k.bindings p en {m with allocation := 2} do
        throw (IO.userError "PNVI witness, distinct true root, or metadata controls")
    else throw (IO.userError "seven exact PNVI roots or metadata")
  else throw (IO.userError "PNVI ordinal inventory or earlier roots/return")

open Admission.SharedAlgebra in
private meta def checkBindTail {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
    {u : TypedBranch.Skeleton.Upstream} {es : List TypedBranch.Skeleton.Emission}
    {k : TypedBranch.Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    (a : Algebra) (src : Admission.Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (old : CommonRest.Holds a k d src p en it) : IO Unit := do
  if bi : BindTail.indexed src p it = true then
    if bk : BindTail.check a p en it = true then
      have joint := BindTail.joint old bi bk
      let literal := ((BindTail.ordinals.zip en.bindTail).filter (BindTail.literalOrdinals.contains ∘ Prod.fst)).map Prod.snd
      unless literal.length == 10 && (literal.map Enumerator.Referent.identity).eraseDups.length == 1 &&
          !BindTail.check a p {en with bindTail := en.bindTail.drop 1} it do
        throw (IO.userError "literal true occurrence was lost or confused with AST identity")
      let some other := Admission.atSlot p.scalar 107 | throw (IO.userError "missing alternate BindLet")
      let mutated := {p with scalar := {p.scalar with slots := p.scalar.slots.map fun q =>
        if q.index == 102 then {q with term := other.term} else q}}
      unless ExactRf.Semantics.evalWith a p.scalar.ast 56 other.term == some (.bool true) &&
          !BindTail.check a mutated en it do
        throw (IO.userError "BindLet tail accepted a different true AST at the original slot")
      checkPnviSeven a src p en it joint
    else throw (IO.userError "remaining BindLet typed roots or denotation")
  else throw (IO.userError "remaining BindLet ordinal inventory")

open Admission.SharedAlgebra in
private meta def checkCommonRest {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
    {u : TypedBranch.Skeleton.Upstream} {es : List TypedBranch.Skeleton.Emission}
    {k : TypedBranch.Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    (a : Algebra) (src : Admission.Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (old : TargetImpl.Holds a k d src p en it) : IO Unit := do
  let supplemented := CommonRest.apply a u k.bindings
  if ci : CommonRest.indexed src p it = true then
    if ck : CommonRest.check supplemented u k.bindings en it = true then
      have joint := CommonRest.joint old ci ck
      let wire := TypedBranch.GuardBinding.Semantics.Decision.wireName
      unless (a "constructor" (wire "NA") Projected.memOrder []).isNone do
        throw (IO.userError "NA constructor shadowed a prior value")
      for i in CommonRest.carrier do
        unless (a "uninterpreted" (wire "aid!164") .int [.event i]).isNone &&
            (a "uninterpreted" (wire "memord!160") Projected.memOrder [.event i]).isNone do
          throw (IO.userError "Common getter shadowed a prior value")
        for j in CommonRest.carrier do
          unless (a "uninterpreted" (wire "crit!146") .bool [.event i,.event j]).isNone do
            throw (IO.userError "Common crit shadowed a prior value")
      for (i,j) in [(0,1),(10,11),(12,13)] do
        let some c := CommonRest.cells[i]? | throw (IO.userError "missing Common cell")
        let some r := en.commonRest[i]? | throw (IO.userError "missing Common root")
        let some s := en.commonRest[j]? | throw (IO.userError "missing alternate Common root")
        unless ExactRf.Semantics.evalWith supplemented en.ast 56 s.term == some (.bool true) &&
            !CommonRest.attached u k.bindings en it i c {r with term := s.term} do
          throw (IO.userError "Common slot accepted another true typed equation")
      unless !CommonRest.check supplemented u k.bindings.tail en it &&
          !CommonRest.check supplemented u k.bindings {en with commonRest := en.commonRest.dropLast} it do
        throw (IO.userError "Common grid accepted a missing rooted action or occurrence")
      checkBindTail supplemented src p en it joint
    else throw (IO.userError "remaining Common typed roots or denotation")
  else throw (IO.userError "remaining Common ordinal inventory")

open Admission.SharedAlgebra in
private meta def checkTargetImpl {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
    {u : TypedBranch.Skeleton.Upstream} {es : List TypedBranch.Skeleton.Emission}
    {k : TypedBranch.Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    (a : Algebra) (src : Admission.Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (old : DependencyGrid.Holds a k d src p en it) : IO Unit := do
  let target := TargetImpl.apply a
  if previous : (TargetImpl.indexed src p it && TargetImpl.replays (TargetImpl.restrict a) src p en) = true then
    if tk : TargetImpl.check target p en it = true then
      have h := Bool.and_eq_true_iff.mp previous
      have joint := TargetImpl.joint old h.1 h.2 tk
      let some boolMax := en.implementation[29]? | throw (IO.userError "missing bool maximum")
      let some c := TargetImpl.coordinates[29]? | throw (IO.userError "missing bool coordinate")
      let wrong : Algebra := fun op name sort args =>
        if op == "uninterpreted" && name == TypedBranch.GuardBinding.Semantics.Decision.wireName c.name &&
          sort == .int && args.isEmpty then some (.int 1) else target op name sort args
      unless !TargetImpl.check (merge a TargetImpl.supplement) p en it && c.value == .int 255 &&
          ExactRf.Semantics.evalWith wrong en.ast 56 boolMax.term == some (.bool false) &&
          !TargetImpl.check wrong p en it &&
          !TargetImpl.check target p {en with implementation := en.implementation.dropLast} it do
        throw (IO.userError "target implementation accepted a wrong bool maximum or omitted root")
      let some x := en.implementation[19]? | throw (IO.userError "missing long root")
      let some y := en.implementation[20]? | throw (IO.userError "missing long long root")
      let some long := TargetImpl.coordinates[19]? | throw (IO.userError "missing long coordinate")
      unless ExactRf.Semantics.evalWith target en.ast 56 y.term == some (.bool true) &&
          !TargetImpl.attached en it 19 long {x with term := y.term} do
        throw (IO.userError "target implementation accepted a different true equation")
      let some nonReturn := p.ret.slots.head? | throw (IO.userError "missing prior return control")
      unless !TargetImpl.replays (TargetImpl.restrict a) src {p with ret := {p.ret with original := nonReturn.installed}} en do
        throw (IO.userError "target implementation preservation accepted a different original return")
      for (i,j) in [(2,18),(18,2)] do
        let some oldTree := p.ret.slots.find? (·.absolute == j) | throw (IO.userError "missing overlap root")
        let some wrongRef := en.implementation[j]? | throw (IO.userError "missing overlap referent")
        let wrongSlots := p.ret.slots.map (fun z => if z.absolute == i then {z with installed := oldTree.installed} else z)
        let wrongRefs := en.implementation.zipIdx.map (fun (r,n) => if n == i then {r with identity := wrongRef.identity} else r)
        unless !TargetImpl.overlap {p with ret := {p.ret with slots := wrongSlots}} en it &&
            !TargetImpl.overlap p {en with implementation := wrongRefs} it do
          throw (IO.userError "implementation overlap accepted a foreign tree or occurrence identity")
      checkCommonRest target src p en it joint
    else throw (IO.userError "typed target implementation or denotation")
  else throw (IO.userError "target implementation inventory or prior-root preservation")

open Admission.SharedAlgebra in
private meta def checkBinaryPowers {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
    {u : TypedBranch.Skeleton.Upstream} {es : List TypedBranch.Skeleton.Emission}
    {k : TypedBranch.Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    (source : Dependencies.Checks k d) (a : Algebra) (src : Admission.Inputs) (p : CommonWindow.Prior)
    (en : Enumerator.Capture) (it : Enumerator.Iteration) (prior : BindSupport.Holds a src p en it) : IO Unit := do
  let a' := BinaryPowers.apply a
  if hi : BinaryPowers.indexed src p en it = true then
    if hb : BinaryPowers.check a' en it = true then
      have binary := BinaryPowers.joint prior hi hb
      let first :: second :: rest := en.binary | throw (IO.userError "missing binary control roots")
      let alternate := {first with term := second.term}
      unless !BinaryPowers.check a en it && !BinaryPowers.check a' {en with binary := second :: rest} it &&
          ExactRf.Semantics.evalWith a' en.ast 56 alternate.term == some (.bool true) &&
          !BinaryPowers.attached en it 0 alternate do
        throw (IO.userError "binary controls: undefined entry, lost slot, or distinct true root")
      let graph := DependencyGrid.apply a' k.bindings k.shape
      if di : DependencyGrid.indexed src p it = true then
        if dk : DependencyGrid.check graph k.bindings k.shape d en it = true then
          have joint := DependencyGrid.joint source binary di dk
          let some e4 := en.dependencies[72]? | throw (IO.userError "missing control-dependency root")
          let some e3 := en.dependencies[73]? | throw (IO.userError "missing alternate control root")
          let some cell := (DependencyGrid.cells d)[72]? | throw (IO.userError "missing E4 control cell")
          let alternative := {e4 with term := e3.term}
          let dropped := {d with projected := {d.projected with
            ctrl := d.projected.ctrl.filter (· != (2,4))}}
          unless cell.fromAid == 2 && cell.toAid == 4 && cell.positive &&
              DependencyGrid.sourceBit k.bindings k.shape .ctrl 2 4 == some true &&
              ExactRf.Semantics.evalWith graph en.ast 56 alternative.term == some (.bool true) &&
              !DependencyGrid.attached en it 72 cell alternative &&
              !DependencyGrid.check graph k.bindings k.shape dropped en it do
            throw (IO.userError "dependency grid accepted a missing inactive edge or a distinct true tree")
          checkTargetImpl graph src p en it joint
        else throw (IO.userError "typed dependency grid or denotation")
      else throw (IO.userError "dependency joint ordinal inventory")
    else throw (IO.userError "typed binary roots or denotation")
  else throw (IO.userError "binary joint ordinal inventory")

private meta def checkCut {c : TypedBranch.Capture} {file : Core.Dynamics.Program}
    {seed : Mem.Concrete.State} {base : Core.Dynamics.Env} {u : Upstream} {es : List Emission}
    (p : Prepared c file seed base) (k : p.Skeleton u es) (rows : List (Fin 5))
    (arm : Fin 5) (returnValue : Int) : IO Unit := do
  let some q := TypedBranch.Initialized.RankedCut.check p k 0 | throw (IO.userError "ranked cut")
  have _raw : ∃ m, Completed q ∅ m := q.replays ∅
  let x := fixed p q.operations 0
  let w := WitnessSmt.RankedReplay.canonical q.operations x
  unless WitnessSmt.RankedReplay.Carrier.rows x == rows && w.rf 1 == 0 && w.rf 4 == arm &&
      readValue p 4 == returnValue && !x.structural .po 0 1 &&
      (sourceFixed p 0).structural .po 1 2 && x.structural .po 1 arm && x.structural .po arm 4 do
    throw (IO.userError "ranked cut activity, initial po or operands")
  unless (x.witness w).check x.active x.initial do
    throw (IO.userError "ranked cut base check")
  let .ok [true,true,true,true,true] := Cat.Cached.evalChecks (x.env w) Cat.RC11.program |
    throw (IO.userError "ranked cut CAT checks")
  pure ()

private meta def checkChainRanks {p : TypedProfile.FileProjection} {file : Core.Dynamics.Program}
    {seed : Mem.Concrete.State} {base : Core.Dynamics.Env} {fuel : Nat}
    (chain : TypedBranch.Prefixed.Chain.Selected p fuel)
    (slot : Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.SlotRun p.global file seed base)
    (prefixPaths : List (List Nat)) (active : List Nat) (guardFrom resultFrom : Nat)
    (takesYes : Bool) (guardValue resultValue : Int) : IO Unit := do
  let a := TypedBranch.Prefixed.Chain.Ranked.project chain slot
  let x := a.fixed 0
  let w := WitnessSmt.RankedReplay.canonical a.carrier x
  let _canonicalSources := a.readSources (a.canonicalPasses 0)
  let _reflectedSources := a.readSources_of_script (a.localHolds 0)
  let _sat := a.localSat 0
  let _labels := a.labels 0
  let _values := a.readValues 0
  let _finalValue := a.finalSlotValue 0
  let some (PLift.up integer) := if h : Silmaril.Compile.Core.Verified.ConvInt.isConvInt file
      chain.body.spine.reader.integerConverter = true then some (PLift.up h) else none |
    throw (IO.userError "chain ranked test: integer converter")
  let some (PLift.up loaded) := if h : Silmaril.Compile.Core.Verified.ConvInt.isConvLoadedIntUsing file
      p.converter chain.body.spine.reader.integerConverter = true then some (PLift.up h) else none |
    throw (IO.userError "chain ranked test: loaded converter")
  let canonicalRun := a.replays 0 ∅ integer loaded
  let reflectedRun := a.replays_of_script 0 ∅ (a.localHolds 0) integer loaded
  if hg : chain.body.spine.last a.initValue = guardValue then
    if hr : chain.body.spine.result a.initValue = resultValue then
      have _canonicalReadout : ∃ final, (a.serial 0).reads = [(a.guardRank,guardValue),(a.resultRank,resultValue)] ∧
          Core.MemoryTrace.Run file ∅ a.entry (List.replicate chain.body.spine.stores.length "Store" ++ ["Load","Store","Load"])
            (TypedBranch.Guard.definedReturn resultValue final) ∧
          Mem.Concrete.InitializedInt.Holds final slot.id slot.addr resultValue := by
        obtain ⟨final,h⟩ := canonicalRun
        exact ⟨final,by simpa only [hg,hr] using h.reads,hr ▸ h.run,hr ▸ h.footprint⟩
      have _reflectedReadout : ∃ choices, WitnessSmt.Represents (WitnessSmt.encode w) choices ∧
          choices.rf a.guardRank = a.guardSource ∧ choices.rf a.resultRank = a.armRank ∧
          ∃ final, Core.MemoryTrace.Run file ∅ a.entry
            (List.replicate chain.body.spine.stores.length "Store" ++ ["Load","Store","Load"])
            (TypedBranch.Guard.definedReturn resultValue final) ∧
            Mem.Concrete.InitializedInt.Holds final slot.id slot.addr resultValue := by
        obtain ⟨choices,repr,_,final,h⟩ := reflectedRun
        exact ⟨choices,repr,h.guardRf,h.resultRf,final,hr ▸ h.run,hr ▸ h.footprint⟩
      pure ()
    else throw (IO.userError "chain ranked test: wrong selected result")
  else throw (IO.userError "chain ranked test: wrong input to the guard")
  unless (a.prefixRanks.map (fun r => (a.path r).2)) == prefixPaths &&
      (WitnessSmt.RankedReplay.Carrier.rows x).map Fin.val == active &&
      (w.rf a.guardRank).val == guardFrom && (w.rf a.resultRank).val == resultFrom &&
      (a.path a.yesRank).2 == chain.body.spine.readerPath ++ chain.body.spine.reader.yesPath &&
      (a.path a.noRank).2 == chain.body.spine.readerPath ++ chain.body.spine.reader.noPath &&
      x.active a.yesRank == takesYes && x.active a.noRank == !takesYes && !x.structural .po 0 a.guardRank &&
      WitnessSmt.RankedReplay.prefixValue a.carrier x a.guardRank == guardValue &&
      WitnessSmt.RankedReplay.prefixValue a.carrier x a.resultRank == resultValue &&
      Core.MemoryTrace.IntSlot.finalValue a.carrier.initial (a.carrier.ops x) == resultValue do
    throw (IO.userError "chain ranked test: paths, activity, RF or payload")

private meta def checkGenericChain {p : TypedProfile.FileProjection} {file : Core.Dynamics.Program}
    {seed : Mem.Concrete.State} {base : Core.Dynamics.Env} {fuel : Nat}
    (q : TypedBranch.Prefixed.Chain.Selected p fuel)
    (slot : Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.SlotRun p.global file seed base)
    (o : Observations) (active : List Nat) (rf ctrl : Preexec.Edges) (testStale : Bool := false) : IO Unit := do
  let some (PLift.up accepted) := if h : o.Accepted p.global then some (PLift.up h) else none |
    throw (IO.userError "generic chain: initializer observation")
  let a := TypedBranch.Prefixed.Chain.Ranked.project q slot
  let l : TypedBranch.Prefixed.Chain.Generic.LocationInput p := ⟨⟨p.global,o,accepted⟩,rfl⟩
  let some checked := TypedBranch.Prefixed.Chain.Generic.check a l 22 |
    throw (IO.userError "generic chain: inventory or span")
  let i := checked.inventory
  let e := TypedBranch.Prefixed.Chain.Generic.preexec a l 22
  let s := TypedBranch.Prefixed.Chain.Generic.source a l 22
  let values := TypedBranch.Prefixed.Chain.Generic.valuation a
  let guard := checked.rankVertex a.guardRank
  let result := checked.rankVertex a.resultRank
  let some (PLift.up bounds) := if h : TypedBranch.Prefixed.Chain.Generic.ReadBounds a l then some (PLift.up h) else none |
    throw (IO.userError "generic chain: model-side read bounds")
  let localW := WitnessSmt.RankedReplay.canonical a.carrier (a.fixed 22)
  let w := checked.lift localW
  let _base := checked.liftBase bounds (a.canonicalPasses 22)
  let _checks := checked.liftChecks (a.canonicalPasses 22) false
  let _report := checked.liftReport (a.canonicalPasses 22) false
  let _extraction := checked.liftSmtExtraction bounds (a.canonicalPasses 22) false
  let model := checked.liftModel localW
  let guardSelector := WitnessSmt.name guard.val
  let resultSelector := WitnessSmt.name result.val
  unless model guardSelector == .int (a.guardSource.val + 1 : Nat) &&
      model resultSelector == .int (a.armRank.val + 1 : Nat) do
    throw (IO.userError "generic chain: pinned SMT selector valuation")
  -- Independent occurrence supplies; both the leaf action numbering and
  -- the condition value are obtained from the joined lanes, not the fixture.
  let runtime ← IO.Process.output {cmd := "gzip", args := #["-dc",
    "benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz"]}
  let .ok doc := Codec.WellFormed.parseDocument runtime.stdout | throw (IO.userError "join runtime")
  unless runtime.exitCode == 0 && doc.commit == TypedProfile.commit do throw (IO.userError "join runtime pin")
  let digest : Digest := ⟨[99]⟩
  let some inputs := TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.supplies
      p doc digest true (fun _ _ => true) 64 |
    throw (IO.userError "normal occurrence supplies")
  let expand := inputs.pureExpand
  let n := 116
  let fullFuel := n+6+q.body.spine.stores.length
  -- Generic ordinary thread 22 is intentionally not the scoped thread 0.
  let some ⟨joined, _alignment⟩ := TypedBranch.Prefixed.Chain.Generic.GuardJoin.controlRun checked w inputs n |
    throw (IO.userError "ranked-to-source guard, order and control alignment")
  let some _ := TypedBranch.Prefixed.Chain.Generic.GuardJoin.memoryRun checked w inputs n |
    throw (IO.userError "ranked-to-source local address/data checks")
  let derive := TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.runWithOrigin checked w
  let some ⟨generated,origin⟩ := derive doc digest true (fun _ _ => true) 64 n |
    throw (IO.userError "ranked-to-source structural cuts with derived occurrence registration")
  for rank in a.prefixRanks ++ [a.guardRank,a.yesRank,a.noRank,a.resultRank] do
    let path := (a.path rank).2
    if h : a.path rank = (.reader,path) then
      have _witness := TypedBranch.Prefixed.Chain.Generic.Receipt.Registration.readerWitness origin rank path h
      unless generated.scope.leaf path == some (TypedBranch.Prefixed.Chain.Generic.rankId rank) do
        throw (IO.userError "generated local leaf lookup")
    else throw (IO.userError "ranked reader leaf in initializer namespace")
  unless (derive {doc with commit := "not-the-pin"} digest true (fun _ _ => true) 64 n).isNone &&
      (derive doc digest false (fun _ _ => true) 64 n).isNone &&
      (derive doc digest true (fun _ _ => false) 64 n).isNone &&
      (derive doc digest true (fun _ _ => true) 0 n).isNone do
    throw (IO.userError "derived occurrence supplies admitted a wrong pin or missing depth/fuel")
  let aliased := {inputs with uid := fun _ => some 1}
  unless (TypedBranch.Prefixed.Chain.Generic.GuardJoin.checkUIDs a aliased).isNone &&
      joined.raw.actions.map Preexec.ActionMap.Row.id == Preexec.ids e do
    throw (IO.userError s!"ranked-to-source static supply: {repr (joined.raw.prod,s.order)}")
  -- The static control list includes both arms; guarded consumption sees one.
  let taken := checked.rankVertex a.armRank
  unless e.ctrl.length == 2 &&
      (e.ctrl.filter fun (x,y) => Preexec.guardedB e e.ctrl values x y) ==
        [(PreexecCat.actionId e guard, PreexecCat.actionId e taken)] do
    throw (IO.userError "static and activity-restricted control stages were conflated")
  let root := q.body.spine.readerPath
  let some frame := TypedBranch.Prefixed.Chain.Producer.ReaderFrame.split q.body.spine.reader.source |
    throw (IO.userError "structural reader frame")
  let testPath := root ++ [0,0,1,0]
  let yesPath := root ++ [0,0,1,1,0]
  let noPath := root ++ [0,0,1,1,1]
  let returnPath := root ++ [0,1]
  let gid := PreexecCat.actionId e guard
  let yid := PreexecCat.actionId e (checked.rankVertex a.yesRank)
  let nid := PreexecCat.actionId e (checked.rankVertex a.noRank)
  let ts := joined.taintScope
  let missingLeaf := {joined.scope with emitted := fun _ => none}
  let env := TypedBranch.Taint.globals [p.global.name]
  let cmpPath := root ++ [0,0,0]
  let some cmp := checkComparisonTaint ts expand (n+3) cmpPath env frame.cmp gid |
    throw (IO.userError "typed comparison must pass structural taint proof")
  let eraseAtom : TypedBranch.Prefixed.Chain.Producer.ReaderFrame.Expansions := fun _ _ _ =>
    some (.mk [] (.object .integer) (.val (.object (.integer 0))))
  unless (Local.checkComparison joined.scope 7 cmpPath frame.cmp gid).isSome &&
      (Local.checkComparison joined.scope 6 cmpPath frame.cmp gid).isNone &&
      (Local.checkComparison missingLeaf 7 cmpPath frame.cmp gid).isNone &&
      (checkComparisonTaint ts expand (n+3) cmpPath env frame.cmp (gid+1)).isNone &&
      (checkComparisonTaint ts expand (n+3) cmpPath (fun _ => none) frame.cmp gid).isNone &&
      (checkComparisonTaint ts expand 6 cmpPath env frame.cmp gid).isNone &&
      (checkComparisonTaint ts eraseAtom (n+3) cmpPath env frame.cmp gid).isNone do
    throw (IO.userError "structural comparison fuel, leaf, lookup, or payload")
  let input := TypedBranch.Taint.bind cmp.val.env cmp.val.atoms frame.branchPat
  let some truth := TypedBranch.Prefixed.Chain.Producer.ReaderFrame.checkTruthTaint ts expand (n+2) testPath input frame.test gid |
    throw (IO.userError "typed truth must pass structural taint proof")
  let armEnv := TypedBranch.Taint.bind truth.val.env truth.val.atoms frame.testPat
  let some yes := TypedBranch.Prefixed.Chain.Producer.ReaderFrame.checkStoreArmTaint ts expand (n+1) yesPath armEnv frame.yes |
    throw (IO.userError "yes store must pass structural taint proof")
  let some no := checkStoreArmTaint ts expand (n+1) noPath yes.val.env frame.no |
    throw (IO.userError "no store must pass structural taint proof")
  let retEnv := TypedBranch.Taint.bind no.val.env (TypedBranch.Taint.union yes.val.atoms no.val.atoms) frame.startPat
  let rid := PreexecCat.actionId e result
  let runPath := returnPath ++ [0,1]
  let some runUid := ts.source.uid runPath | throw (IO.userError "return run UID")
  let some (.mk ann (.pure (.mk pa ty (.call fn [dest,.mk aa aty (.sym _)])))) := ts.source.expansion runPath |
    throw (IO.userError "registered return payload")
  let spoofed : Silmaril.Cerberus.Bmc.GlobalScalarInit.Body := .mk ann (.pure (.mk pa ty (.call fn [dest,.mk aa aty (.sym p.global.name)])))
  let spoof := {ts with source := {ts.source with inline := fun i => if i == runUid then some spoofed else ts.source.inline i}}
  let some returned := checkReturnTaint ts expand (n+4) returnPath retEnv frame.ret rid |
    throw (IO.userError "typed return must pass structural taint proof")
  unless returned.value.atoms == [rid] &&
      (checkReturnTaint spoof expand (n+4) returnPath retEnv frame.ret rid).isNone &&
      (checkReturnTaint {ts with source := missingLeaf} expand (n+4) returnPath retEnv frame.ret rid).isNone &&
      (checkReturnTaint ts (fun e p b => if e == runPath ++ [0] then none else expand e p b)
        (n+4) returnPath retEnv frame.ret rid).isNone &&
      (checkReturnTaint ts expand 5 returnPath retEnv frame.ret rid).isNone &&
      (checkReturnTaint ts expand (n+4) returnPath (fun _ => none) frame.ret rid).isNone do
    throw (IO.userError "structural return atom, binder, fuel, or registration")
  unless (Local.checkTruth joined.scope 3 testPath frame.test).isSome &&
      (Local.checkTruth joined.scope 2 testPath frame.test).isNone &&
      (Local.checkTruth joined.scope 3 testPath frame.yes).isNone &&
      (Local.checkStoreArm joined.scope 5 yesPath frame.yes yid).isSome &&
      (Local.checkStoreArm joined.scope 5 noPath frame.no nid).isSome &&
      (Local.checkStoreArm missingLeaf 5 yesPath frame.yes yid).isNone &&
      (Local.checkStoreArm joined.scope 4 yesPath frame.yes yid).isNone &&
      (Local.checkReturn joined.scope 5 returnPath frame.ret (PreexecCat.actionId e result)).isSome &&
      (Local.checkReturn {joined.scope with inline := fun _ => none} 5 returnPath frame.ret
        (PreexecCat.actionId e result)).isNone &&
      (Local.checkReturn joined.scope 5 returnPath frame.save (PreexecCat.actionId e result)).isNone &&
      (checkTruthTaint {ts with childIds := fun _ => none} expand (n+2) testPath input frame.test gid).isNone &&
      (checkTruthTaint ts expand 5 testPath input frame.test gid).isNone &&
      (checkStoreArmTaint ts expand (n+1) noPath yes.val.env frame.no).isSome &&
      (checkStoreArmTaint ts expand (n+1) yesPath (TypedBranch.Taint.put armEnv p.global.name [gid]) frame.yes).isNone &&
      (checkStoreArmTaint ts (fun _ _ _ => none) (n+1) yesPath armEnv frame.yes).isNone do
    throw (IO.userError "structural truth/arm cutoff, scope, or shape")
  let _selected := TypedBranch.Prefixed.Chain.Generic.GuardJoin.selected_local checked (a.canonicalPasses 22)
  let _rf := checked.liftRfEdges (a.canonicalPasses 22)
  let _operands := checked.liftOperands (a.canonicalPasses 22)
  let _sources := checked.liftReadSources (a.canonicalPasses 22)
  let _partition := checked.partition
  let _rankMap := i.rankId a.guardRank
  let _initializerPath := i.rankPath 0
  let _takenPath := i.rankPath a.yesRank
  let _untakenPath := i.rankPath a.noRank
  let _location := checked.sameLocation guard result
  unless Preexec.ids e == List.range (active.length+1) && e.initialActions.map Preexec.Action.id == [0] &&
      (Preexec.ids e).filter (Preexec.activeB e values) == active &&
      s.order.contains (0,1) && e.po.contains (1,2) && !(e.po.any (fun (x,y) => x == 0 || y == 0)) &&
      e.ctrl == ctrl && e.asw.isEmpty && checked.loc guard result &&
      (i.path (i.vertex a.yesRank.succ)).2 == q.body.spine.readerPath ++ q.body.spine.reader.yesPath &&
      (i.path (i.vertex a.noRank.succ)).2 == q.body.spine.readerPath ++ q.body.spine.reader.noPath &&
      BaseWitness.checkPreexec e values (checked.candidate w).witness do
    throw (IO.userError "generic chain: partition, activity, order, location or base witness")
  if testStale then
    let some first := a.prefixRanks.head? | throw (IO.userError "generic chain: expected a prefix store")
    let stale := {w with rf := fun v => if v = guard then checked.rankVertex first else w.rf v}
    if BaseWitness.checkPreexec e values (checked.candidate stale).witness then
      throw (IO.userError "generic chain: base witness accepted stale RF")
    let tight := {o with hi := a.initValue}
    let some (PLift.up fitsInit) := if h : tight.Accepted p.global then some (PLift.up h) else none |
      throw (IO.userError "generic chain: narrow bound should still admit initializer")
    let narrow : TypedBranch.Prefixed.Chain.Generic.LocationInput p := ⟨⟨p.global,tight,fitsInit⟩,rfl⟩
    let some narrowChecked := TypedBranch.Prefixed.Chain.Generic.check a narrow 22 |
      throw (IO.userError "generic chain: narrow bound should not change inventory or location")
    let n := TypedBranch.Prefixed.Chain.Generic.preexec a narrow 22
    if decide (TypedBranch.Prefixed.Chain.Generic.ReadBounds a narrow) then
      throw (IO.userError "generic chain: narrow bounds admitted the result")
    if h : BaseWitness.checkPreexec n values (narrowChecked.candidate (narrowChecked.lift localW)).witness = true then
      throw (IO.userError "generic chain: base witness accepted an out-of-bound result")
    else
      let _rejected : ¬ narrowChecked.script.Holds (narrowChecked.liftModel localW) :=
        fun sat => h ((narrowChecked.liftModel_holds_iff (a.canonicalPasses 22)).mp sat)
      pure ()
  let .ok (.execution view) := checked.extractCached w false |
    throw (IO.userError "generic chain: cached pinned RC11 candidate")
  unless view.raceFree && view.witness.rf == rf do
    throw (IO.userError "generic chain: extracted RF or race status")
  if testStale then
    let z : WitnessSmt.Choices (Preexec.ids e).length :=
      ⟨fun v => if v == guard || v == result then w.rf v else i.vertex 0, fun v => 2 * w.clock v⟩
    let init := checked.rankVertex 0
    unless z.rf init != w.rf init && z.clock init != w.clock init do
      throw (IO.userError "generic chain: expected noncanonical unused selector and clock")
    if hbase : BaseWitness.checkPreexec e values (checked.candidate z).witness = true then
      let bits := [true,true,true,true,true]
      if hcat : (Cat.Cached.evalChecks (checked.candidateEnv z false) Cat.RC11.program).toOption = some bits then
        have ok : Cat.Cached.evalChecks (checked.candidateEnv z false) Cat.RC11.program = .ok bits := by
          cases h : Cat.Cached.evalChecks (checked.candidateEnv z false) Cat.RC11.program <;>
            simp_all [Except.toOption]
        have pass : WitnessSmt.Passes (checked.metadata.fixed values) z := by
          refine ⟨(PreexecSmt.baseCheck_eq _ _ checked.partition _).trans hbase,bits,?_,rfl⟩
          rw [PreexecSmt.evalChecks_eq checked.metadata values z false]
          exact (Cat.Cached.evalChecks_eq _ _).symm.trans ok
        let assignment := WitnessSmt.encode z
        have sat : checked.script.Holds assignment :=
          (WitnessSmt.script_holds_iff _ (WitnessSmt.encode_wellTyped z) (WitnessSmt.encode_represents z)).mpr pass
        let _reflected := TypedBranch.Prefixed.Chain.Generic.GuardJoin.reflected_run checked sat
          (a.canonicalPasses 22) inputs fullFuel
        let decoded := WitnessSmt.decode assignment (WitnessSmt.encode_inRange z)
        let some ⟨replay,_⟩ := TypedBranch.Prefixed.Chain.Generic.GuardJoin.controlRun checked decoded inputs n |
          throw (IO.userError "decoded guard and control join")
        let some _ := TypedBranch.Prefixed.Chain.Generic.GuardJoin.memoryRun checked decoded inputs n |
          throw (IO.userError "decoded local address/data checks")
        let some _ := TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.run
            checked decoded doc digest true (fun _ _ => true) 64 n |
          throw (IO.userError "decoded structural cuts with derived occurrence registration")
        unless replay.reader == joined.reader && replay.raw.prod == joined.raw.prod do
          throw (IO.userError "decoded guard join changed the source computation")
        unless decoded.rf init != w.rf init && decoded.clock init != w.clock init do
          throw (IO.userError "generic chain: noncanonical choices lost when decoding")
        let .ok (.execution actual) := checked.extractCached decoded false |
          throw (IO.userError "generic chain: noncanonical extraction rejected")
        unless actual.raceFree && actual.witness.rf == rf do
          throw (IO.userError "generic chain: noncanonical RF or race status")
      else
        throw (IO.userError "generic chain: noncanonical pinned CAT rejected")
    else
      throw (IO.userError "generic chain: noncanonical base check rejected")

private meta def checkPrefixed {c : TypedBranch.Capture} {file : Core.Dynamics.Program}
    {seed : Mem.Concrete.State} {base : Core.Dynamics.Env} (ready : Prepared c file seed base) : IO Unit := do
  let p := c.projection
  unless (TypedBranch.Prefixed.check p).isNone do
    throw (IO.userError "prefixed test: admitted the original unprefixed reader")
  let some (.procedure loc marker rt args suffix) := p.file.funs.lookup p.reader |
    throw (IO.userError "prefixed test: original typed procedure")
  let store (g : Sym) (value : Int) : Body := .mk [] (.bound (.mk [] (.action (.mk .pos (.mk .unknown ()
    (.store false (.mk [] .ctype (.val (.ctype (Mem.Concrete.intType []))))
      (.mk [] (.object .pointer) (.sym g))
      (.mk [] (.loaded .integer) (.val (.loaded (.specified (.integer value))))) .na))))))
  let body (g : Sym) (values : List Int) : Body := values.foldr
    (fun value tail => .mk [] (.sseq (.mk [] (.base (none,.unit))) (store g value) tail)) suffix
  let project (g : Sym) (values : List Int) : {p' : TypedProfile.FileProjection // p'.global = p.global} :=
    let file := {p.file with funs := p.file.funs.insert p.reader (.procedure loc marker rt args (body g values))}
    have same : Bmc.GlobalScalarInit.select file p.converter = Bmc.GlobalScalarInit.select p.file p.converter := by
      unfold Bmc.GlobalScalarInit.select
      rfl
    ⟨⟨p.wire,file,p.converter,p.reader,p.global,same.trans p.selectedGlobal⟩,rfl⟩
  let some empty := TypedBranch.Prefixed.Chain.check p 0 |
    throw (IO.userError "chain test: rejected the empty spine")
  checkChainRanks empty ready.slot [] [1,2,4] 0 2 true 17 23
  let observed := TypedBranch.Initialized.SlotRun.observations ready.slot ready.createId ready.storeId
  checkGenericChain empty ready.slot observed [0,1,2,3,5] [(1,2),(3,5)] [(2,4),(2,3)]
  let d := project p.global.name [18,17]
  let doubles := d.val
  let some chain := TypedBranch.Prefixed.Chain.check doubles 2 |
    throw (IO.userError "chain test: rejected the two-store spine")
  let doubleSlot : Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.SlotRun doubles.global file seed base :=
    d.property.symm ▸ ready.slot
  checkChainRanks chain doubleSlot [[0,0],[1,0,0]] [1,2,3,4,6] 2 4 true 17 23
  checkGenericChain chain doubleSlot observed [0,1,2,3,4,5,7] [(3,4),(5,7)] [(4,6),(4,5)] true
  let spine := chain.body.spine
  let wantRows : List TypedBranch.SourceRow := [([0,0],.pos,.store .na),([1,0,0],.pos,.store .na)] ++
    (TypedBranch.Prefixed.ReaderRows c.reader).map (fun r => ([1,1] ++ r.1,r.2))
  unless spine.stores == [([0,0],18),([1,0,0],17)] && spine.readerPath == [1,1] &&
      chain.body.budget == 130 && decide (chain.body.rows = wantRows) &&
      spine.last 17 == spine.reader.compare && spine.reader.yes.literal == 23 &&
      (TypedBranch.Prefixed.Chain.check doubles 1).isNone &&
      (TypedBranch.Prefixed.Chain.check (project p.converter [18,17]).val 2).isNone do
    throw (IO.userError "chain test: rooted paths, terminal inputs, or rejection")
  let extended := (project p.global.name [18]).val
  let some q := TypedBranch.Prefixed.check extended | throw (IO.userError "prefixed test: typed selector")
  let suffixRows := (TypedBranch.Prefixed.ReaderRows c.reader).map
    (Silmaril.Compile.Core.Verified.StrongSequence.embed 1)
  let wanted : List TypedBranch.SourceRow := ([0,0],.pos,.store .na) :: suffixRows
  unless decide (q.rows = wanted) && q.value == 18 && q.suffix.compare == 17 &&
      (TypedBranch.select extended).isNone do
    throw (IO.userError "prefixed test: relocation, operands or legacy shape boundary")
  let id := ready.slot.id
  let addr := ready.slot.addr
  let m := ready.slot.memory
  let ptr : Core.Dynamics.Val := .object (.pointer (.allocated id addr))
  let env := Core.Dynamics.extendEnv [(extended.global.name,ptr)] base
  have lookup : env.lookup extended.global.name = some ptr := by simp [env, Core.Dynamics.extendEnv]
  if hi : ready.old = 17 then
    if hz : q.value = 18 then
      have initialized : Mem.Concrete.InitializedInt.Holds m id addr 17 := hi ▸ ready.slot.initialized
      let some (PLift.up chainInteger) := if h : Silmaril.Compile.Core.Verified.ConvInt.isConvInt file
          spine.reader.integerConverter = true then some (PLift.up h) else none |
        throw (IO.userError "chain test: integer converter")
      let some (PLift.up chainLoaded) := if h : Silmaril.Compile.Core.Verified.ConvInt.isConvLoadedIntUsing file
          doubles.converter spine.reader.integerConverter = true then some (PLift.up h) else none |
        throw (IO.userError "chain test: loaded converter")
      if hcount : spine.stores.length = 2 then
        if hresult : spine.result 17 = 23 then
          have _chainRun : ∃ final, Core.MemoryTrace.Run file ∅ (chain.entry base id addr m)
              ["Store","Store","Load","Store","Load"] (TypedBranch.Guard.definedReturn 23 final) ∧
              Mem.Concrete.InitializedInt.Holds final id addr 23 := by
            simpa [spine,hcount,hresult] using chain.complete (file := file) (labels := ∅) base initialized chainInteger chainLoaded
          pure ()
        else throw (IO.userError "chain test: expected true-arm result 23")
      else throw (IO.userError "chain test: expected two stores")
      have _execution : ∃ mid, Core.MemoryTrace.Run file ∅ (q.entry env m) ["Store"] (q.suffixEntry env mid) ∧
          Mem.Concrete.InitializedInt.Holds mid id addr 18 := by
        obtain ⟨mid,_,plan,held⟩ := q.execute (file := file) (labels := ∅) lookup initialized
        exact ⟨mid,plan.replay.2.1,hz ▸ held⟩
      let some checked := TypedBranch.Prefixed.checkSuffix q |
        throw (IO.userError "prefixed test: erased suffix checker")
      let sameGlobal : extended.global = p.global := (project p.global.name [18]).property
      let slot : Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.SlotRun extended.global file seed base :=
        sameGlobal.symm ▸ ready.slot
      let some single := TypedBranch.Prefixed.Chain.check extended 1 |
        throw (IO.userError "chain ranked test: rejected the false-arm spine")
      checkChainRanks single slot [[0,0]] [1,2,4,5] 1 4 false 18 31
      checkGenericChain single slot observed [0,1,2,3,5,6] [(2,3),(5,6)] [(3,5),(3,4)]
      let projected := TypedBranch.Prefixed.Ranked.project checked slot
      let fixed := projected.fixed 0
      let w := WitnessSmt.RankedReplay.canonical projected.carrier fixed
      unless projected.rows.length == 5 && projected.carrier.initial == 17 &&
          (WitnessSmt.RankedReplay.Carrier.rows fixed).map Fin.val == [1,2,4,5] &&
          (w.rf 2).val == 1 && (w.rf 5).val == 4 &&
          decide (projected.path 0 = (.initializer,Stage.store.path)) &&
          (projected.path 3).2 == 1 :: c.reader.yesPath && (projected.path 4).2 == 1 :: c.reader.noPath &&
          (projected.path 5).2 == 1 :: c.reader.resultPath &&
          WitnessSmt.RankedReplay.prefixValue projected.carrier fixed 2 == 18 &&
          WitnessSmt.RankedReplay.prefixValue projected.carrier fixed 5 == 31 &&
          !fixed.structural .po 0 1 && fixed.structural .po 1 2 && fixed.structural .po 2 4 do
        throw (IO.userError "prefixed test: local projection or canonical rf")
      have _pass := projected.canonicalPasses 0
      have _sat := projected.localSat 0
      let some (PLift.up falseArm) := if h : q.taken = false then some (PLift.up h) else none |
        throw (IO.userError "prefixed test: false arm decision")
      unless ready.old == c.reader.compare && ready.value == 23 do
        throw (IO.userError "prefixed test: opposite arm")
      let some (PLift.up hv) := if h : q.resultValue = 31 then some (PLift.up h) else none |
        throw (IO.userError "prefixed test: false arm payload")
      let some (PLift.up integer) := if h : Silmaril.Compile.Core.Verified.ConvInt.isConvInt file q.suffix.integerConverter = true
        then some (PLift.up h) else none | throw (IO.userError "prefixed test: integer converter")
      let some (PLift.up loaded) := if h : Silmaril.Compile.Core.Verified.ConvInt.isConvLoadedIntUsing file extended.converter
        q.suffix.integerConverter = true then some (PLift.up h) else none | throw (IO.userError "prefixed test: loaded converter")
      let witness := WitnessSmt.RankedReplay.canonical projected.carrier fixed
      let assignment := WitnessSmt.encode witness
      let reports := fun final => (projected.serial 0).reads = [(2,18),(5,31)] ∧
        Core.MemoryTrace.Run file ∅ projected.entry ["Store","Load","Store","Load"]
          (TypedBranch.Guard.definedReturn 31 final) ∧ Mem.Concrete.InitializedInt.Holds final slot.id slot.addr 31
      have report (final : Mem.Concrete.State)
          (agree : TypedBranch.Prefixed.Ranked.Agreement projected 0 ∅ (projected.serial 0).toLinked final) :
          reports final := by
        refine ⟨?_,hv ▸ agree.run,hv ▸ agree.footprint⟩
        rw [agree.reads,hz,hv]
        rfl
      have _canonical : ∃ final, reports final := by
        obtain ⟨final,agrees⟩ := projected.replays 0 ∅ integer loaded
        exact ⟨final,report final agrees⟩
      have _reflected : ∃ w, WitnessSmt.Represents assignment w ∧ w.rf 2 = 1 ∧ w.rf 5 = 4 ∧
          ∃ final, reports final := by
        obtain ⟨w,rep,_,guardRf,resultRf,final,agrees⟩ :=
          projected.replays_of_script 0 ∅ (projected.localHolds 0) integer loaded
        have arm_eq : projected.armRank = 4 := by
          simp [TypedBranch.Prefixed.Ranked.Projection.armRank,falseArm]
          rfl
        exact ⟨w,rep,guardRf,resultRf.trans arm_eq,final,report final agrees⟩
      have _completed : ∃ final, ∃ pf : Mem.Concrete.IntRange q.value, ∃ af : Mem.Concrete.IntRange q.resultValue,
          Core.MemoryTrace.IntSlot.RoutedReplay file ∅ id addr (q.entry env m) 17
            [.write q.value pf,.read,.write q.resultValue af,.read] [18,31]
            ⟨.value (.loaded (.specified (.integer q.resultValue))),[],final⟩ q.resultValue ∧
          Core.MemoryTrace.Run file ∅ (q.entry env m) ["Store","Load","Store","Load"]
            (TypedBranch.Guard.definedReturn 31 final) ∧ Mem.Concrete.InitializedInt.Holds final id addr 31 := by
        obtain ⟨final,done⟩ := checked.complete (file := file) (labels := ∅) (base := base) initialized integer loaded
        obtain ⟨pf,af,replayed⟩ := done.replay
        have reads : [q.value,q.resultValue] = [18,31] := by rw [hz,hv]
        exact ⟨final,pf,af,reads ▸ replayed,hv ▸ done.run,hv ▸ done.slot⟩
      pure ()
    else throw (IO.userError "prefixed test: store value")
  else throw (IO.userError "prefixed test: initializer value")
  let wrong := (project p.converter [18]).val
  unless (TypedBranch.Prefixed.check wrong).isNone do
    throw (IO.userError "prefixed test: accepted wrong prefix pointer operand")

set_option maxRecDepth 2048 in
open Admission.OrdinaryVerdicts.Reverse.Race in
private meta def checkCapturedChain {c : TypedBranch.Capture} {file : Core.Dynamics.Program}
    {seed : Mem.Concrete.State} {base : Core.Dynamics.Env} (prepared : Prepared c file seed base)
    (u : Upstream) (es : List Emission) (m : Projected.Capture) : IO Unit := do
  let some ch := TypedBranch.Prefixed.Chain.check c.projection 0 |
    throw (IO.userError "captured chain: checked typed source")
  let some e := m.executions.head? | throw (IO.userError "captured chain: first model")
  let some store := es.find? (fun s => s.identity.root == .initializer && s.identity.origin == .store) |
    throw (IO.userError "captured chain: initializer emission")
  let some alloc := es.find? (fun s => s.identity.origin == .create) |
    throw (IO.userError "captured chain: Create emission")
  let num (tag : String) := (e.readout store.aid tag).bind (fun x => Projected.addressValue e x.value)
  let some addr := num "base" | throw (IO.userError "captured chain: observed PNVI base")
  let some last := num "max" | throw (IO.userError "captured chain: observed PNVI maximum")
  let some (.write initial) := TypedBranch.Prefixed.Chain.Generic.Receipt.observed e store.aid |
    throw (IO.userError "captured chain: observed initializer operand")
  -- Supply the model-side setup for this fixture, independently of the Raw address.
  let o : Observations := ⟨alloc.aid,store.aid,1,⟨addr⟩,(last-addr+1).toNat,4,TargetBounds.low,TargetBounds.high,some initial⟩
  let some (PLift.up accepted) := if h : o.Accepted c.projection.global then some (PLift.up h) else none |
    throw (IO.userError "captured chain: model-side location input")
  let loc : TypedBranch.Prefixed.Chain.Generic.LocationInput c.projection := ⟨⟨c.projection.global,o,accepted⟩,rfl⟩
  let a := TypedBranch.Prefixed.Chain.Ranked.project ch prepared.slot
  let some g := TypedBranch.Prefixed.Chain.Generic.check a loc 22 |
    throw (IO.userError "captured chain: checked inventory")
  -- The per-leaf join is independent of all final relation lists, including
  -- on the inactive store and the two distinct initializer occurrences.
  let stripped := {u with rawPo := [], rawCtrl := [], po := [], asw := [], ctrl := []}
  let checkLeaf := TypedBranch.Prefixed.Chain.Generic.Receipt.Registration.check g
  let vertices := Cat.vertices (Preexec.ids (TypedBranch.Prefixed.Chain.Generic.preexec a loc 22)).length
  for v in vertices do
    let some r := checkLeaf stripped es.reverse v |
      throw (IO.userError "captured chain: pointwise typed registration")
    unless r.binding.1.aid == v.val do
      throw (IO.userError "captured chain: pinned action at typed occurrence")
  let guard := g.rankVertex a.guardRank
  let some r := checkLeaf stripped es guard |
    throw (IO.userError "captured chain: guard registration")
  let pin := r.binding.1
  let runtime ← IO.Process.output {cmd := "gzip", args := #["-dc",
    "benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz"]}
  let .ok doc := Codec.WellFormed.parseDocument runtime.stdout |
    throw (IO.userError "captured chain runtime")
  let w := g.lift (WitnessSmt.RankedReplay.canonical a.carrier (a.fixed 22))
  let some ⟨_,origin⟩ := TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.runWithOrigin
      g w doc ⟨[99]⟩ true (fun _ _ => true) 64 116 |
    throw (IO.userError "captured chain normalized scoped production")
  let some ⟨t,ht⟩ := (TypedBranch.Prefixed.Chain.Generic.Receipt.rootedSiteAt g guard).attach |
    throw (IO.userError "captured chain rooted guard site")
  have he : r.binding.2 = t.val := by
    have er := r.resolved
    simp [TypedBranch.Prefixed.Chain.Generic.Receipt.siteAt,ht] at er
    exact er.symm
  have premise : TypedBranch.Prefixed.Chain.Generic.Receipt.Registration.PinLeaf
      c.projection stripped es t.val pin :=
    he ▸ ⟨r.emitted,r.identity,r.reader,r.actionRow,r.rowUnique,r.unique⟩
  let path := (a.path a.guardRank).2
  if hp : a.path a.guardRank = (.reader,path) then
    let witnessed := TypedBranch.Prefixed.Chain.Generic.Receipt.Registration.generatedReader
      origin a.guardRank path hp t ht premise
    unless witnessed.registered.binding.1.aid == pin.aid do
      throw (IO.userError "generated guard registration key")
  else throw (IO.userError "guard is not a reader occurrence")
  let uid := pin.uid + 100000
  let aid := pin.aid + 100000
  let differentPath := { pin.identity with path := 99 :: pin.identity.path }
  let noRow := {stripped with rows := stripped.rows.filter (fun row => row.id != pin.aid)}
  unless TypedBranch.Prefixed.Chain.Generic.Receipt.observed e pin.aid == some (.read 17) &&
      (checkLeaf stripped (es.filter (· != pin)) guard).isNone &&
      (checkLeaf stripped ({pin with aid := aid, identity := differentPath} :: es) guard).isNone &&
      (checkLeaf stripped ({pin with uid := uid, identity := differentPath} :: es) guard).isNone &&
      (checkLeaf stripped ({pin with uid := uid, aid := aid} :: es) guard).isNone &&
      (checkLeaf noRow es guard).isNone do
    throw (IO.userError "captured chain: operand lookup, missing registration or registration collision")
  let some k := TypedBranch.Prefixed.Chain.Generic.Receipt.checkStatic g u es |
    throw (IO.userError "captured chain: static receipt")
  let some en := Enumerator.decode (← fixture "pnvi-seven-enumerator") |
    throw (IO.userError "PNVI seven enumerator")
  let some cat := CatSource.decode (← fixture "cat-source") | throw (IO.userError "CAT source")
  let some deps := Dependencies.decode (← fixture "dependencies") | throw (IO.userError "dependencies")
  let sample := fun p => TypedBranch.Prefixed.Chain.Generic.Receipt.checkSample k p en cat deps 0
  let some checked := sample m | throw (IO.userError "captured chain: sample receipt")
  unless k.upstreamId guard == some 2 do throw (IO.userError "mapped guard read")
  let some (PLift.up hselector) := if h : checked.readFromSelector w guard = some 1 then
      some (PLift.up h) else none |
    throw (IO.userError "captured guard rf_inv did not match the local initializer-store selector")
  let _codec := checked.readFromSelector_decode_encode w guard hselector
  let _reflected : ∀ (ρ : Silmaril.Logic.Smt.Model), g.script.Holds ρ →
      ∃ hr, checked.readFromSelector (WitnessSmt.decode ρ hr) guard = some 1 := by
    intro ρ holds
    obtain ⟨hr, _, agrees⟩ := checked.readFromSelector_of_holds holds hselector
    exact ⟨hr, agrees⟩
  -- The universal implication is not vacuous: the fixture's signed read
  -- bounds make the locally constructed lift model satisfy the same script.
  let some (PLift.up hb) := if hb : TypedBranch.Prefixed.Chain.Generic.ReadBounds a loc then
      some (PLift.up hb) else none |
    throw (IO.userError "captured chain: signed read bounds for local script")
  let pass := a.canonicalPasses 22
  let _inhabited := _reflected _ (g.liftSatisfies hb pass)
  -- Keep the captured model and all other witness fields. Create is a distinct
  -- active non-read Event, so the changed selector reaches the value comparison.
  let create := g.inventory.vertex 0
  let some created := checked.execution.source 0 | throw (IO.userError "captured Create Event")
  let some obs := checked.execution.readout 2 "rf-inv" | throw (IO.userError "captured rf_inv")
  let changed := {w with rf := fun v => if v == guard then create else w.rf v}
  unless k.upstreamId (changed.rf guard) == some 0 && !created.read &&
      Projected.truth checked.execution created.guardValue == some true &&
      obs.value != created.event && (checked.readFromSelector changed guard).isNone do
    throw (IO.userError "captured guard rf_inv changed-selector control")
  -- The real typed reader starts with a strong sequence, not a Boolean let or if.
  unless (CoreBoolSpine.Effectful.view 128 [] c.reader.source).isNone do
    throw (IO.userError "pinned reader unexpectedly fits the effectful Boolean prefix")
  let some guards := TypedBranch.GuardBinding.decode (← fixture "guard") | throw (IO.userError "guard")
  let some mem := MemoryAssertions.decode (← fixture "memory") | throw (IO.userError "memory")
  let some bounds := TargetBounds.decode (← fixture "bounds") | throw (IO.userError "bounds")
  let some locations := SameLocation.decode (← fixture "same-loc") | throw (IO.userError "same_loc")
  let some sk := check c (TypedBranch.Initialized.SlotRun.observations prepared.slot
      prepared.createId prepared.storeId) prepared.first u es | throw (IO.userError "source certificate")
  let some static := Dependencies.checkStaticActivity sk deps guards | throw (IO.userError "static activity")
  let some target := TargetBounds.link static mem bounds | throw (IO.userError "target link")
  let some linked := SameLocation.link target locations | throw (IO.userError "location equation link")
  let initStore := g.rankVertex 0
  let some cell := checked.readWriteCell linked guard initStore |
    throw (IO.userError "installed read-to-write same_loc cell")
  unless cell.ends == (2,1) && (checked.readWriteCell linked initStore guard).isNone do
    throw (IO.userError "installed same_loc endpoints or orientation")
  -- Start from one fully admitted valuation of the same projected execution.
  let some admission := Admission.decode (← fixture "admission") >>= (·.slices.head?) |
    throw (IO.userError "admitted RF slice")
  let some it := en.iterations[0]? | throw (IO.userError "admitted RF iteration")
  let some ret := ReturnJoin.decode (← fixture "return") >>= (·.slices.head?) | throw (IO.userError "return")
  let some ptr := PointerSupport.decode (← fixture "pointer") | throw (IO.userError "pointer")
  let some payload := WritePayload.decode (← fixture "write-payload") | throw (IO.userError "payload")
  let some exactRf := ExactRf.decode (← fixture "exact-rf") | throw (IO.userError "exact RF")
  let inputs : Admission.Inputs := ⟨guards,bounds,ptr,locations,payload,exactRf,cat,ret,checked.execution⟩
  let some ⟨table, admitted⟩ := (Admission.check admission en it inputs).attach |
    throw (IO.userError "full RF admission")
  let some links := Admission.linkReader (i := inputs) static mem | throw (IO.userError "admitted RF links")
  let _tableOrigin := Admission.table_of_check admitted
  let cert := Admission.sound admission en it inputs table admitted
  let selected := (Admission.sourceAndReturn admission en it inputs table admitted
    links.cat links.rf links.pointer links.write links.target links.compare links.ret).1
  let av := table.valuation.rf
  let fixed := g.metadata.fixed (TypedBranch.Prefixed.Chain.Generic.valuation a)
  let localW := fixed.witness w
  let some events := k.projectEvents links.exactLink | throw (IO.userError "admitted RF Event inventory join")
  let emb := events.equiv
  -- Read every clock from the admitted table, including inactive Event 4.
  -- This is a witness for the clock correspondence, not a candidate report.
  let co := table.valuation.coClock
  let clockW : BaseWitness.Witness _ := { localW with clock := fun v => co (emb.symm v).val }
  let ⟨_, _, _, _, _, _, catSat, _⟩ := cert.1
  if classified : ∀ i : Fin Branch.Rows, fixed.initial (emb i) = decide (i.val = 0) then
    have checkedClocks (i : Fin Branch.Rows) :
        BaseWitness.Witness.checkClock clockW fixed.initial (emb i) = true := by
      have clockEq : clockW.clock (emb i) = co i.val := by simp [clockW]
      obtain ⟨q, hq, _, hs, iffClock⟩ :=
        CatSource.Semantics.coInit_checkClock_iff links.cat table.valuation emb clockW fixed.initial
          i (classified i) clockEq
      exact iffClock.mp (catSat q hq hs)
    have _allVertices (v : _) : BaseWitness.Witness.checkClock clockW fixed.initial v = true := by
      simpa using checkedClocks (emb.symm v)
    unless (List.ofFn fun i : Fin Branch.Rows =>
        table.get (wireName "co_clk!153") (Admission.eventVec i.val)) ==
          ([0,1,1,2,2,1] : List Int).map (fun z => some (.int z)) do
      throw (IO.userError "admitted co_init clock cells, including the inactive store")
  else throw (IO.userError "admitted co_init initial-rank classification")
  -- An intentionally swapped embedding cannot realize the occurrence map.
  unless k.upstreamId (emb 5) != some 2 do
    throw (IO.userError "admitted RF swapped-read control")
  let ranked := g.liftReadSources pass
  let localRf := ExactRf.Semantics.reindexWitness emb localW
  let act := fun j => fixed.active (emb j)
  let project (r : ExactRf.Semantics.Read) (j : WritePayload.Semantics.Ordinary)
      (inv : ExactRf.Semantics.src av r = WritePayload.Semantics.row j)
      (pick : localW.rfInv (emb (ExactRf.Semantics.readEvent r)) = emb (WritePayload.Semantics.row j))
      (aid : (WritePayload.Semantics.store j).aid = (WritePayload.Semantics.row j).val) : IO Unit := do
    let rd := ExactRf.Semantics.readEvent r
    let src := WritePayload.Semantics.row j
    let ⟨_, signed, pointerSat, _, writeSat, common, _, _⟩ := cert.1
    let result := links.rf.reads links.pointer links.write links.target av common pointerSat writeSat signed r
    let wrAct : WritePayload.Semantics.active av.write j = true := by
      simpa only [WritePayload.Semantics.active, ← inv] using result.sourceActive
    let hy := links.write.activeWrite links.target av.write writeSat signed j wrAct
    let x := ExactRf.Semantics.primitive av r
    let y : TypedBranch.GuardBinding.Semantics.Loaded := .specified (WritePayload.Semantics.store j).literal
    -- These are correlations to the local metadata, not facts inferred just
    -- from admission. Read and write operands above come from exact roots.
    if aligned : (localRf.kind rd).isRead = true ∧ act rd = true ∧ act src = true ∧ (localRf.kind src).isWrite = decide (ExactRf.Semantics.typeAt src = .store) ∧
        localRf.sameLoc rd src = true ∧ localRf.value.readSpecified rd = x.isSpecified ∧
        localRf.value.integerRange rd = some
          (decide (av.guard.int (wireName TypedBranch.GuardBinding.Semantics.Decision.minName) ≤ av.guard.field x) &&
            decide (av.guard.field x ≤ av.guard.int (wireName TypedBranch.GuardBinding.Semantics.Decision.maxName))) ∧
        localRf.value.unspecified rd src = !y.isSpecified ∧
        localRf.value.readEqIndexed rd src = decide (x = y) then
      let ⟨rdKind, rdOn, wrOn, wrKind, same, spec, range, unspec, eq⟩ := aligned
      have readOn : PointerSupport.Semantics.active av.pnvi rd = true := by
        change PointerSupport.Semantics.active av.pnvi (ExactRf.Semantics.readEvent r) = true
        refine Fin.cases ?_ (fun j => ?_) r
        · rfl
        · have hj : j = 0 := Subsingleton.elim _ _
          subst j
          rfl
      have rdGuard : av.act rd.val = act rd := (links.rf.guards av common rd).trans (readOn.trans rdOn.symm)
      have wrGuard : av.act src.val = act src := (links.rf.guards av common src).trans (wrAct.trans wrOn.symm)
      have locBit : av.pnvi.location.sameLoc rd.val src.val = true := by
        simpa only [inv] using result.orderedLocation
      have h : ExactRf.Semantics.ScalarReadSpecializes av r src localRf act :=
        ⟨inv, (ExactRf.Semantics.reindex_selector_iff emb localW rd src).mpr pick,
          rdKind, rdOn, rdGuard, wrGuard, links.rf.types av common src, wrKind, locBit.trans same.symm,
          ⟨x, result.readValue, spec, range, fun _ => ⟨y, aid ▸ hy, unspec, fun _ => eq⟩⟩⟩
      have _localAccept := (links.rf.scalarReadCheck_iff av r src localRf act h).mp (common.2 r).2
      unless localRf.checkRead act rd do throw (IO.userError "admitted RF local read did not pass")
    else throw (IO.userError "admitted RF metadata/scalar correlations")
  if endpoints : k.upstreamId (g.rankVertex a.guardRank) = some 2 ∧
      k.upstreamId (g.rankVertex a.guardSource) = some 1 ∧
      k.upstreamId (g.rankVertex a.resultRank) = some 5 ∧
      k.upstreamId (g.rankVertex a.armRank) = some 3 then
    have ranks : emb 2 = g.rankVertex a.guardRank ∧ emb 1 = g.rankVertex a.guardSource ∧
        emb 5 = g.rankVertex a.resultRank ∧ emb 3 = g.rankVertex a.armRank :=
      ⟨(events.endpoint_iff 2 _).mpr endpoints.1,
      (events.endpoint_iff 1 _).mpr endpoints.2.1,
      (events.endpoint_iff 5 _).mpr endpoints.2.2.1,
      (events.endpoint_iff 3 _).mpr endpoints.2.2.2⟩
    project 0 0 selected.guardSource (by
      change localW.rfInv (emb 2) = emb 1
      rw [ranks.1, ranks.2.1]
      exact ranked.1) rfl
    project 1 1 selected.resultSource (by
      change localW.rfInv (emb 5) = emb 3
      rw [ranks.2.2.1, ranks.2.2.2]
      exact ranked.2) rfl
  else throw (IO.userError "admitted RF ranked endpoints")
  -- Co-captured verdict checkpoint; restrict only the older CAT indices.
  let some full := CatSource.decode (← fixture "verdict-cat-source") | throw (IO.userError "verdict CAT")
  let some allEnum := Enumerator.decode (← fixture "verdict-enumerator") | throw (IO.userError "verdict queue")
  let eco := Admission.OrdinaryVerdicts.catView full
  let ee := Admission.OrdinaryVerdicts.enumeratorView allEnum
  let some ei := ee.iterations.head? | throw (IO.userError "ECO iteration")
  let some ea := Admission.decode (← fixture "verdict-admission") >>= (·.slices.head?) |
    throw (IO.userError "ECO admission")
  let some eg := Projected.decode (← fixture "verdict-projected") >>= (·.executions.head?) |
    throw (IO.userError "ECO projection")
  let some er := ReturnJoin.decode (← fixture "verdict-return") >>= (·.slices.head?) |
    throw (IO.userError "ECO return")
  let eiData : Admission.Inputs := {inputs with ret := er, graph := eg}
  let some et := Admission.check ea ee ei eiData | throw (IO.userError "ECO admitted table")
  let p := TypedBranch.Prefixed.Chain.Generic.preexec a loc 22
  let v := TypedBranch.Prefixed.Chain.Generic.valuation a
  unless BaseWitness.checkPreexec p v (g.candidate w).witness do
    throw (IO.userError "independently reconstructed local witness rejected")
  let some (.int observedReadClock) := et.get (wireName "co_clk!153") (Admission.eventVec 5) |
    throw (IO.userError "observed result-read clock")
  unless w.clock (emb 5) != observedReadClock do
    throw (IO.userError "expected a different canonical local read clock")
  let η := g.candidateEnv w false
  -- The reverse interpretation has no model-readout input, even for the clocks.
  let sourceInv := (g.candidate w).witness.rfInv
  let some ⟨ex, builtEx⟩ := (Admission.OrdinaryVerdicts.Reverse.build η emb sourceInv).attach |
    throw (IO.userError "source-driven ordinary extension")
  unless (Cat.vertices Branch.Rows).map ex.noThinAirClock == [0,1,2,3,0,4] do
    throw (IO.userError "unexpected source predecessor clocks")
  let atom := ExactRf.Semantics.evalTreeWith (Admission.OrdinaryVerdicts.Reverse.algebra ex) full.rf.ast 56
  let l := CatSource.clock "sb_rf!184" 0
  let r := CatSource.clock "sb_rf!184" 1
  unless atom (CatSource.lt l r) == some (.bool true) &&
      (atom (ExactRf.app .int "lt" "<" [l,r])).isNone &&
      (atom (ExactRf.ctor .int "Load")).isNone && (atom (ExactRf.app .int "true" "true" [])).isNone &&
      (atom (ExactRf.eq (CatSource.bool true) l)).isNone do
    throw (IO.userError "reverse algebra accepted a mistyped live operand")
  let some dep := CatSource.decode (← fixture "psc-dependencies-cat-source") |
    throw (IO.userError "PSC dependency terms")
  let some depQueue := Enumerator.decode (← fixture "psc-dependencies-enumerator") |
    throw (IO.userError "PSC dependency queue")
  if hd : Admission.OrdinaryVerdicts.Reverse.PscDependencies.indexed dep depQueue = true then
    have _sbOther := Admission.OrdinaryVerdicts.Reverse.PscDependencies.sb_other_loc_of_build builtEx dep depQueue hd
    have _scb := Admission.OrdinaryVerdicts.Reverse.PscDependencies.scb_of_build builtEx dep depQueue hd
    pure ()
  else throw (IO.userError "PSC dependency grid or equation shape")
  let some otherTerm := dep.find "sb_neq_loc" 1 2 | throw (IO.userError "PSC support control row")
  let wrongDep := {dep with entries := dep.entries.map fun r =>
    if r.ends == ("sb_neq_loc",0,0) then {r with term := otherTerm.term} else r}
  unless !Admission.OrdinaryVerdicts.Reverse.PscDependencies.indexed wrongDep depQueue do
    throw (IO.userError "PSC dependency accepted wrong Event-pair equation")
  let some scbRow := dep.find "scb" 1 5 | throw (IO.userError "SCB pivot control row")
  let child (t i : Nat) : Option Nat := do
    let .app _ args ← dep.rf.ast.terms[t]? | none
    args[i]?
  let some inner := [1,0,1,0,0,2].foldlM child scbRow.term |
    throw (IO.userError "SCB nested composition")
  let some pivot := child inner 0 | throw (IO.userError "SCB first pivot")
  let some replacement := (child inner 1).bind (fun t => child t 0) |
    throw (IO.userError "SCB second guard")
  let some (.app decl (guard :: rest)) := dep.rf.ast.terms[pivot]? |
    throw (IO.userError "SCB first guard")
  let wrongPivot := {dep with rf := {dep.rf with ast := {dep.rf.ast with
    terms := dep.rf.ast.terms.set! pivot (.app decl (replacement :: rest))}}}
  unless guard != replacement &&
      MemoryAssertions.tablesOk wrongPivot.rf.ast && Enumerator.agreesCat depQueue wrongPivot &&
      !Admission.OrdinaryVerdicts.Reverse.PscDependencies.indexed wrongPivot depQueue do
    throw (IO.userError "SCB accepted the wrong guard on a nested pivot")
  let some fence := CatSource.decode (← fixture "psc-fence-dependencies-cat-source") |
    throw (IO.userError "PSC fence helper terms")
  let some fenceQueue := Enumerator.decode (← fixture "psc-fence-dependencies-enumerator") |
    throw (IO.userError "PSC fence helper queue")
  if hf : Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies.indexed fence fenceQueue = true then
    have _fences := Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies.holds_of_build builtEx fence fenceQueue hf
    pure ()
  else throw (IO.userError "PSC fence helper grid or equation shape")
  let some hbf := fence.find "hbf" 0 0 | throw (IO.userError "hbf control equation")
  let some fhb := fence.find "fhb" 0 0 | throw (IO.userError "fhb control equation")
  let some (.app op [_, rhs]) := fence.rf.ast.terms[hbf.term]? |
    throw (IO.userError "hbf equality operands")
  let some (.app _ [foreign, _]) := fence.rf.ast.terms[fhb.term]? |
    throw (IO.userError "fhb equality operands")
  let wrongFence := {fence with rf := {fence.rf with ast := {fence.rf.ast with
    terms := fence.rf.ast.terms.set! hbf.term (.app op [foreign,rhs])}}}
  unless MemoryAssertions.tablesOk wrongFence.rf.ast && Enumerator.agreesCat fenceQueue wrongFence &&
      !Admission.OrdinaryVerdicts.Reverse.PscFenceDependencies.indexed wrongFence fenceQueue do
    throw (IO.userError "hbf accepted the fhb relation at the same Event pair")
  let scClass := {η with set := fun s i => (s == .sc && i == emb 1) || η.set s i}
  unless η.active (emb 1) && (Admission.OrdinaryVerdicts.Reverse.build scClass emb sourceInv).isNone do
    throw (IO.userError "fence helper source cut accepted an active SC event")
  if hf : Admission.OrdinaryVerdicts.Reverse.Fr.indexed full allEnum = true then
    if hc : Admission.OrdinaryVerdicts.Reverse.Fr.checkReads full ex = true then
      if hs : Admission.OrdinaryVerdicts.Reverse.checkSelector η sourceInv = true then
        have _fr := Admission.OrdinaryVerdicts.Reverse.Fr.holds_of_build builtEx hs full allEnum hf hc
        pure ()
      else throw (IO.userError "reverse FR source selector")
    else throw (IO.userError "reverse FR read partition")
  else throw (IO.userError "reverse FR grid, root shape or operand identities")
  let some wrongRf := full.find "rf-map" 3 2 | throw (IO.userError "FR wrong-pivot map operand")
  let wrongFr := {full with entries := full.entries.map fun r =>
    if r.ends == ("rf-map",1,2) then {r with term := wrongRf.term} else r}
  unless Enumerator.agreesCat allEnum wrongFr &&
      !Admission.OrdinaryVerdicts.Reverse.Fr.indexed wrongFr allEnum do
    throw (IO.userError "FR accepted a wrong RF pivot map without changing the installed roots")
  let differentRead := {η with set := fun s j =>
    (s == .r && j == emb 1) || (η.set s j && !(s == .w && j == emb 1))}
  let some wrongRead := Admission.OrdinaryVerdicts.Reverse.build differentRead emb sourceInv |
    throw (IO.userError "FR control source build")
  unless !Admission.OrdinaryVerdicts.Reverse.Fr.checkReads full wrongRead do
    throw (IO.userError "FR accepted a change to the non-reader complement")
  if hm : Admission.OrdinaryVerdicts.Reverse.Mo.indexed full allEnum = true then
    if hr : Admission.OrdinaryVerdicts.Reverse.Fr.checkReads full ex = true then
      if hc : Admission.OrdinaryVerdicts.Reverse.Mo.checkOrdering η w.clock = true then
        have _mo := Admission.OrdinaryVerdicts.Reverse.Mo.holds_of_build builtEx w.clock hc full allEnum hm hr
        pure ()
      else throw (IO.userError "MO source CO-map ordering")
    else throw (IO.userError "MO static writer partition")
  else throw (IO.userError "MO grid, root shape or CO-map identities")
  let some common := CatSource.decode (← fixture "common-co-cat-source") | throw (IO.userError "Common CO terms")
  let some commonQueue := Enumerator.decode (← fixture "common-co-enumerator") | throw (IO.userError "Common CO queue")
  if hi : Admission.OrdinaryVerdicts.Reverse.CommonCo.indexed common commonQueue = true then
    if hc : Admission.OrdinaryVerdicts.Reverse.CommonCo.checkClocks ex (w.clock ∘ emb) = true then
      have _co := Admission.OrdinaryVerdicts.Reverse.CommonCo.holds_of_check ex (w.clock ∘ emb) hc common commonQueue hi
      pure ()
    else throw (IO.userError "source Common CO clock batch")
  else throw (IO.userError "indexed Common CO clock window")
  let evalCommon clock term := ExactRf.Semantics.evalWith
    (Admission.OrdinaryVerdicts.Reverse.algebra (Admission.OrdinaryVerdicts.Reverse.Mo.withClocks ex clock))
    common.rf.ast 56 term
  let some clock4 := common.find "clock" 4 4 | throw (IO.userError "inactive Common clock")
  let some apart13 := common.find "apart" 1 3 | throw (IO.userError "Common distinctness pair")
  let badSign j := if j.val == 4 then 0 else w.clock (emb j)
  let tied j := if j.val == 3 then w.clock (emb 1) else w.clock (emb j)
  unless !(ex.active (emb.symm (emb 4))) &&
      evalCommon badSign clock4.term == some (.bool false) &&
      evalCommon tied apart13.term == some (.bool false) do
    throw (IO.userError "Common clocks accepted inactive zero or a live same-location tie")
  let badClock := w.clock ∘ Equiv.swap (emb 1) (emb 3)
  let badClockWitness := {(g.candidate w).witness with clock := badClock}
  let initial j := ((g.candidate w).event j).thread == .initial
  unless (Cat.vertices Branch.Rows).all (fun j => badClockWitness.checkClock initial (emb j)) do
    throw (IO.userError "MO clock-order control should preserve the source clock signs")
  let some mo13 := full.find "mo" 1 3 | throw (IO.userError "MO clock-order control row")
  let evalMo clock := ExactRf.Semantics.evalWith
    (Admission.OrdinaryVerdicts.Reverse.algebra (Admission.OrdinaryVerdicts.Reverse.Mo.withClocks ex (clock ∘ emb)))
    full.rf.ast 56 mo13.term
  unless !Admission.OrdinaryVerdicts.Reverse.Mo.checkOrdering η badClock &&
      evalMo w.clock == some (.bool true) && evalMo badClock == some (.bool false) do
    throw (IO.userError "reversed source clocks did not falsify the installed MO(1,3) equation")
  if hg : Admission.OrdinaryVerdicts.Reverse.Hb.indexed full allEnum = true then
    if hi : Admission.OrdinaryVerdicts.Reverse.Hb.checkInputs η emb = true then
      if hr : Admission.OrdinaryVerdicts.Reverse.Hb.checkRank η emb = true then
        have _hb := Admission.OrdinaryVerdicts.Reverse.Hb.holds_of_build builtEx hi full allEnum hg
        have _rank := Admission.OrdinaryVerdicts.Reverse.Hb.rank_of_check hr
        pure ()
      else throw (IO.userError "reverse HB steps do not advance the source rank")
    else throw (IO.userError "reverse HB source release/initial partition")
  else throw (IO.userError "reverse HB grid, shape or operand attachment")
  let releaseHead := {η with set := fun s i => (s == .rel && i == emb 1) || η.set s i}
  unless !Admission.OrdinaryVerdicts.Reverse.Hb.checkInputs releaseHead emb do
    throw (IO.userError "reverse HB accepted a new release-sequence head")
  let backwardAsw := {η with rel := fun r i j =>
    (r == .asw && i == emb 5 && j == emb 1) || η.rel r i j}
  unless Admission.OrdinaryVerdicts.Reverse.Hb.checkInputs backwardAsw emb &&
      !Admission.OrdinaryVerdicts.Reverse.Hb.checkRank backwardAsw emb do
    throw (IO.userError "reverse HB rank ignored a live ASW back edge")
  let some order := CatSource.decode (← fixture "primitive-order-cat-source") | throw (IO.userError "primitive order terms")
  let some orderQueue := Enumerator.decode (← fixture "primitive-order-enumerator") | throw (IO.userError "primitive order queue")
  let primitive : Admission.OrdinaryVerdicts.Reverse.ClockJoint.Slice := ⟨order,orderQueue⟩
  let lostInactivePo := {η with rel := fun r i j => η.rel r i j && !(r == .po && i == emb 2 && j == emb 4)}
  let addedInactiveAsw := {η with rel := fun r i j => η.rel r i j || (r == .asw && i == emb 4 && j == emb 5)}
  let some wrongPo := Admission.OrdinaryVerdicts.Reverse.build lostInactivePo emb sourceInv |
    throw (IO.userError "inactive PO control build")
  let some wrongAsw := Admission.OrdinaryVerdicts.Reverse.build addedInactiveAsw emb sourceInv |
    throw (IO.userError "inactive ASW control build")
  let some po24 := order.find "po" 2 4 | throw (IO.userError "raw PO root into inactive Event 4")
  let some asw45 := order.find "asw" 4 5 | throw (IO.userError "raw ASW root out of inactive Event 4")
  let evalOrder x root := ExactRf.Semantics.evalWith
    (Admission.OrdinaryVerdicts.Reverse.algebra (Admission.OrdinaryVerdicts.Reverse.Mo.withClocks x (w.clock ∘ emb)))
    order.rf.ast 56 root
  unless !η.active (emb 4) &&
      !Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.checkSource order wrongPo &&
      !Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.checkSource order wrongAsw &&
      evalOrder wrongPo po24.term == some (.bool false) && evalOrder wrongAsw asw45.term == some (.bool false) do
    throw (IO.userError "primitive order masked a change at an inactive endpoint")
  let some hbExport := CatSource.decode (← fixture "hb-export-cat-source") |
    throw (IO.userError "HB export CAT terms")
  let some hbExportQueue := Enumerator.decode (← fixture "hb-export-enumerator") |
    throw (IO.userError "HB export queue")
  let out : Admission.OrdinaryVerdicts.Reverse.ClockJoint.Slice := ⟨hbExport,hbExportQueue⟩
  let some row := hbExport.find "hb-export" 1 2 | throw (IO.userError "HB export control root")
  let some wrongBody := CatSource.EcoRows.lhs hbExport "hb" 2 1 |
    throw (IO.userError "opposite CAT HB operand")
  let some (.app _ [_,rhs]) := hbExport.rf.ast.terms[row.term]? | throw (IO.userError "HB export equation")
  let some (.app head [body,ga,gb]) := hbExport.rf.ast.terms[rhs]? | throw (IO.userError "HB export guards")
  let unwired := {hbExport with rf := {hbExport.rf with ast := {hbExport.rf.ast with
    terms := hbExport.rf.ast.terms.set! rhs (.app head [wrongBody,ga,gb])}}}
  unless body != wrongBody && Admission.OrdinaryVerdicts.Reverse.Hb.indexed unwired hbExportQueue &&
      Admission.OrdinaryVerdicts.Reverse.HbExport.wired unwired row == some false &&
      !Admission.OrdinaryVerdicts.Reverse.HbExport.indexed {out with cat := unwired} do
    throw (IO.userError "HB export accepted a reversed CAT HB operand at the same queue slot")
  let some ecoCapture := CatSource.decode (← fixture "eco-rows") | throw (IO.userError "ECO terms")
  let some ecoQueue := Enumerator.decode (← fixture "eco-enumerator") | throw (IO.userError "ECO queue")
  let ec : Admission.OrdinaryVerdicts.Reverse.ClockJoint.Slice := ⟨ecoCapture,ecoQueue⟩
  let some eco12 := ecoCapture.find "eco" 1 2 | throw (IO.userError "ECO control root")
  let some rf21 := ecoCapture.find "rf-map" 2 1 | throw (IO.userError "opposite RF operand")
  let some (.app _ [_,ecoRhs]) := ecoCapture.rf.ast.terms[eco12.term]? | throw (IO.userError "ECO equation")
  let some (.app _ [ecoBody,_,_]) := ecoCapture.rf.ast.terms[ecoRhs]? | throw (IO.userError "ECO guards")
  let some (.app op [rf12,tail]) := ecoCapture.rf.ast.terms[ecoBody]? | throw (IO.userError "ECO union")
  let flippedRf := {ecoCapture with rf := {ecoCapture.rf with ast := {ecoCapture.rf.ast with
    terms := ecoCapture.rf.ast.terms.set! ecoBody (.app op [rf21.term,tail])}}}
  let droppedMap := {ecoCapture with entries := ecoCapture.entries.filter fun r =>
    !(r.key == "rf-map" && r.fromAid == 1 && r.toAid == 2)}
  unless rf12 != rf21.term && Admission.OrdinaryVerdicts.Reverse.Fr.indexed flippedRf ecoQueue &&
      Admission.OrdinaryVerdicts.Reverse.Mo.indexed flippedRf ecoQueue &&
      !CatSource.EcoRows.ecoWired flippedRf eco12 &&
      !Admission.OrdinaryVerdicts.Reverse.Eco.indexed {ec with cat := flippedRf} &&
      !Admission.OrdinaryVerdicts.Reverse.Eco.indexed {ec with cat := droppedMap} do
    throw (IO.userError "ECO accepted a reversed or missing RF operand")
  let some release := CatSource.decode (← fixture "release-sequence-cat-source") |
    throw (IO.userError "release-sequence CAT terms")
  let some releaseQueue := Enumerator.decode (← fixture "release-sequence-enumerator") |
    throw (IO.userError "release-sequence queue")
  let rel : Admission.OrdinaryVerdicts.Reverse.ClockJoint.Slice := ⟨release,releaseQueue⟩
  let atomicTail := {η with set := fun s i => η.set s i && !(s == .na && i == emb 1)}
  let some withAtomicTail := Admission.OrdinaryVerdicts.Reverse.build atomicTail emb sourceInv |
    throw (IO.userError "atomic tail control build")
  let some prime11 := release.find "rs_prime" 1 1 | throw (IO.userError "rs_prime diagonal")
  let checkPrime := ExactRf.Semantics.evalWith (Admission.OrdinaryVerdicts.Reverse.algebra withAtomicTail)
    release.rf.ast 56 prime11.term
  let some rs12 := release.find "rs" 1 2 | throw (IO.userError "release composition control")
  let some newPivot := CatSource.EcoRows.lhs release "rfstar" 0 1 | throw (IO.userError "other star operand")
  let some (.app _ [_,rsRhs]) := release.rf.ast.terms[rs12.term]? | throw (IO.userError "rs equation")
  let some (.app _ [rsBody,_,_]) := release.rf.ast.terms[rsRhs]? | throw (IO.userError "rs guards")
  let some (.app _ (firstPivot :: _)) := release.rf.ast.terms[rsBody]? | throw (IO.userError "rs pivots")
  let some (.app conj [pivotGuard,prime,oldPivot]) := release.rf.ast.terms[firstPivot]? |
    throw (IO.userError "rs pivot operands")
  let rewired := {release with rf := {release.rf with ast := {release.rf.ast with
    terms := release.rf.ast.terms.set! firstPivot (.app conj [pivotGuard,prime,newPivot])}}}
  unless checkPrime == some (.bool false) &&
      !Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.checkTail atomicTail && oldPivot != newPivot &&
      Enumerator.agreesCat releaseQueue rewired && !CatSource.EcoRows.rsWired rewired rs12 &&
      !Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.indexed {rel with cat := rewired} do
    throw (IO.userError "release sequence accepted a new atomic tail or incorrect star pivot")
  let some raceCapture := CatSource.decode (← fixture "race-rows-cat-source") |
    throw (IO.userError "race/conflict CAT terms")
  let some raceQueue := Enumerator.decode (← fixture "race-rows-enumerator") |
    throw (IO.userError "race/conflict queue")
  let races : Admission.OrdinaryVerdicts.Reverse.ClockJoint.Slice := ⟨raceCapture,raceQueue⟩
  let writer a := η.set .w (emb a)
  let atomic a := η.set .a (emb a)
  let wrongThread := {η with rel := fun r a b => η.rel r a b || (r == .ext && a == emb 1 && b == emb 2)}
  let some race12 := raceCapture.find "race" 1 2 | throw (IO.userError "race control root")
  let some fwdHb := CatSource.EcoRows.lhs raceCapture "hb" 1 2 | throw (IO.userError "race forward HB")
  let some (.app _ [_,rrhs]) := raceCapture.rf.ast.terms[race12.term]? | throw (IO.userError "race equality")
  let some (.app _ [rbody,_,_]) := raceCapture.rf.ast.terms[rrhs]? | throw (IO.userError "race guards")
  let some (.app _ [_,diff]) := raceCapture.rf.ast.terms[rbody]? | throw (IO.userError "race externality")
  let some (.app _ [diff,_]) := raceCapture.rf.ast.terms[diff]? | throw (IO.userError "race atomic filter")
  let some (.app _ [_,negated]) := raceCapture.rf.ast.terms[diff]? | throw (IO.userError "race inverse HB")
  let some (.app neg [backHb]) := raceCapture.rf.ast.terms[negated]? | throw (IO.userError "race inverse HB negation")
  let doubled := {raceCapture with rf := {raceCapture.rf with ast := {raceCapture.rf.ast with
    terms := raceCapture.rf.ast.terms.set! negated (.app neg [fwdHb])}}}
  unless backHb != fwdHb && Admission.OrdinaryVerdicts.Reverse.Hb.indexed doubled raceQueue &&
      !CatSource.EcoRows.raceWired doubled race12 &&
      !Admission.OrdinaryVerdicts.Reverse.Race.indexed {races with cat := doubled} writer atomic &&
      !Admission.OrdinaryVerdicts.Reverse.Race.checkThreads wrongThread &&
      !Admission.OrdinaryVerdicts.Reverse.Race.indexed races (fun a => writer a && a != 4) atomic &&
      !Admission.OrdinaryVerdicts.Reverse.Race.indexed races writer (fun a => atomic a || a == 1) do
    throw (IO.userError "race/conflict accepted altered thread, inactive writer or atomic classes")
  let some commonTid := CatSource.decode (← fixture "common-tid-cat-source") |
    throw (IO.userError "Common TID terms")
  let some tidQueue := Enumerator.decode (← fixture "common-tid-enumerator") |
    throw (IO.userError "Common TID queue")
  let tid : Admission.OrdinaryVerdicts.Reverse.ClockJoint.Slice := ⟨commonTid,tidQueue⟩
  let some tid4 := commonTid.find "tid" 4 4 | throw (IO.userError "inactive Common TID root")
  let some tid5 := commonTid.find "tid" 5 5 | throw (IO.userError "ordinary Common TID root")
  let localTag := {ex with threadLabel := fun a => if η.set .i (emb a) then -1 else 22}
  let clockedTag := Admission.OrdinaryVerdicts.Reverse.Mo.withClocks localTag (w.clock ∘ emb)
  let tagAt4 := ExactRf.Semantics.evalWith (Admission.OrdinaryVerdicts.Reverse.algebra clockedTag)
    commonTid.rf.ast 56 tid4.term
  let misplaced := {commonTid with entries := commonTid.entries.map fun r =>
    if r.key == "tid" && r.fromAid == 4 then {r with slots := tid5.slots} else r}
  let wrongInitial := {η with set := fun s i => η.set s i || (s == .i && i == emb 4)}
  unless !ex.active 4 && (Cat.vertices Branch.Rows).map ex.threadLabel == [-1,0,0,0,0,0] &&
      (Cat.vertices Branch.Rows).all (fun a => (Cat.vertices Branch.Rows).all fun b =>
        (localTag.threadLabel a != localTag.threadLabel b) == η.rel .ext (emb a) (emb b)) &&
      !Admission.OrdinaryVerdicts.Reverse.CommonTid.checkSource tid localTag && tagAt4 == some (.bool false) &&
      !Admission.OrdinaryVerdicts.Reverse.CommonTid.indexed {tid with cat := misplaced} &&
      !Admission.OrdinaryVerdicts.Reverse.CommonTid.checkPartition wrongInitial emb do
    throw (IO.userError "Common TID accepted wrong numeric label, queue slot or initial partition")
  let some raceProjection := Projected.decode (← fixture "race-rows-projected") |
    throw (IO.userError "co-captured race projection")
  unless Projected.check raceProjection raceQueue raceCapture deps u do
    throw (IO.userError "co-captured CAT/queue/projection agreement")
  let [raceView] := raceProjection.executions | throw (IO.userError "race projection iteration count")
  unless Extraction.select [1,2] [((0,1),true),((2,0),true),((1,2),false),((2,1),true)] == [(2,1)] do
    throw (IO.userError "race projection filter or polarity")
  let slices : Admission.OrdinaryVerdicts.Reverse.ClockJoint.Slices :=
    ⟨⟨full,allEnum⟩,⟨dep,depQueue⟩,⟨fence,fenceQueue⟩,⟨common,commonQueue⟩⟩
  let badInv j := if j == emb 2 then emb 3 else sourceInv j
  let some badEx := Admission.OrdinaryVerdicts.Reverse.build η emb badInv |
    throw (IO.userError "unexpected failure before checking reverse RF control")
  unless !Admission.OrdinaryVerdicts.Reverse.checkSelector η badInv &&
      !Admission.OrdinaryVerdicts.Reverse.proveTemplates full badEx do
    throw (IO.userError "future source RF accepted by reverse ordinary templates")
  let rmwClass := {η with set := fun s i => (s == .w && i == emb 2) || η.set s i}
  unless !Admission.OrdinaryVerdicts.Reverse.checkSelector rmwClass sourceInv do
    throw (IO.userError "RMW classification accepted on the reverse load/store cut")
  let agree := Admission.PrimitiveAgreement.check links.exactLink eco ee ei ea eiData et
  if ok : agree emb η = true then
    have _primitives := Admission.PrimitiveAgreement.agreement_of_check
      links.exactLink eco ee ei ea eiData et emb η ok
    let pairs (r : Cat.BaseRel) := (Cat.vertices Branch.Rows).flatMap fun i =>
      (Cat.vertices Branch.Rows).filterMap fun j =>
        if η.active (emb i) && η.active (emb j) && η.baseRel r (emb i) (emb j) then
          some (i.val,j.val) else none
    unless pairs .rf == [(1,2),(3,5)] && pairs .co == [(0,1),(0,3),(1,3)] do
      throw (IO.userError "unexpected unprojected local primitive edges")
  else
    for i in Cat.vertices Branch.Rows do
      for j in Cat.vertices Branch.Rows do
        if η.active (emb i) && η.active (emb j) then
          for (tag,r) in [("rf-map",Cat.BaseRel.rf),("co-map",Cat.BaseRel.co)] do
            let bit := Admission.PrimitiveAgreement.observed eco et tag i j
            unless bit == some (η.baseRel r (emb i) (emb j)) do
              throw (IO.userError s!"local {tag} mismatch ({i.val},{j.val}): installed={bit}, local={η.baseRel r (emb i) (emb j)}")
    throw (IO.userError "ECO admission primitive join")
  -- Change the local vertex numbering, not the Event identities.
  let renumber := Equiv.swap (emb 0) (emb 3)
  let newActive v := η.active (renumber.symm v)
  let newRel r x y := η.rel r (renumber.symm x) (renumber.symm y)
  let newSet s v := η.set s (renumber.symm v)
  let newVisible v := η.visible (renumber.symm v)
  let η' := {η with active := newActive, rel := newRel, set := newSet, visible := newVisible}
  let compare := Admission.PrimitiveAgreement.compare eco et
  unless compare (emb.trans renumber) η' && !compare (emb.trans renumber) η do
    throw (IO.userError "local primitive reindex was not identity-sensitive")
  let reversed := {η with rel := fun r i j => match r with
    | .rf => η.rel .rf j i | r => η.rel r i j}
  let foreign := {η with rel := fun r i j => match r with
    | .co => (i == emb 3 && j == emb 0) || η.rel .co i j | r => η.rel r i j}
  unless !compare emb reversed && !compare emb foreign do
    throw (IO.userError "reversed RF or foreign CO cell accepted")
  -- The coherence theorem uses the same expanded checkpoint, and the local
  -- environment remains the canonical source candidate, not a receipt copy.
  let hbText ← IO.FS.readFile "tests/cerberus/fixtures/global-reader-branch-verdict-hb-v1.txt"
  let some hr := Admission.HbProjection.decode hbText | throw (IO.userError "ECO HB readouts")
  let some ⟨cq, built⟩ := (Admission.CohProjection.prepare eco eg et hr).attach |
    throw (IO.userError "ECO coherence environment")
  let verdictText ← IO.FS.readFile "tests/cerberus/fixtures/global-reader-branch-verdict-readouts-v1.txt"
  let some vr := Admission.OrdinaryVerdicts.decode verdictText | throw (IO.userError "ordinary readouts")
  let some ⟨ops, read⟩ := (Admission.OrdinaryVerdicts.operands eco et).attach |
    throw (IO.userError "ordinary installed operands")
  let lostPo := {cq.env with rel := fun r a b => if r == .po && a == 1 && b == 2 then false else cq.env.rel r a b}
  unless !Admission.OrdinaryVerdicts.bindingCheck ops hr lostPo do
    throw (IO.userError "source sb accepted after breaking po(1,2)")
  if hv : Admission.OrdinaryVerdicts.check links.exactLink full allEnum ei ea eiData et hr vr = true then
    if hbind : Admission.OrdinaryVerdicts.bindingCheck ops hr cq.env = true then
      if hs : Cat.RC11.CoherenceSupport.check emb cq.env η = true then
        if hsc : Admission.OrdinaryVerdicts.emptyScFence η = true then
          have ordinary := Admission.OrdinaryVerdicts.local_ordinary_of_check links.exactLink full allEnum ei ea
            eiData et hr vr cq built hv ops read hbind emb η (Cat.RC11.CoherenceSupport.of_check hs) hsc
          if hrev : Admission.OrdinaryVerdicts.Reverse.ClockJoint.check η emb sourceInv ex w.clock slices = true then
            if hp : Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.indexed order orderQueue = true then
              if hsrc : Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.checkSource order ex = true then
                if hi : Admission.OrdinaryVerdicts.Reverse.Hb.checkInputs η emb = true then
                  if ho : Admission.OrdinaryVerdicts.Reverse.HbExport.indexed out = true then
                    if heco : Admission.OrdinaryVerdicts.Reverse.Eco.indexed ec = true then
                      if hreads : Admission.OrdinaryVerdicts.Reverse.Fr.checkReads ecoCapture ex = true then
                        if hs : Admission.OrdinaryVerdicts.Reverse.checkSelector η sourceInv = true then
                          if ht : Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.checkTail η = true then
                            if hrel : Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.indexed rel = true then
                              have _joint := Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.joint_of_source
                                builtEx ordinary w.clock slices primitive out ec rel hrev hp hsrc hi ho heco hreads hs ht hrel
                              if hpart : Admission.OrdinaryVerdicts.Reverse.CommonTid.checkPartition η emb = true then
                                if hmem : Admission.OrdinaryVerdicts.Reverse.Race.checkMemory η = true then
                                  if hrace : Admission.OrdinaryVerdicts.Reverse.Race.indexed races writer atomic = true then
                                    if htidx : Admission.OrdinaryVerdicts.Reverse.CommonTid.indexed tid = true then
                                      if htnum : Admission.OrdinaryVerdicts.Reverse.CommonTid.checkSource tid ex = true then
                                        have tidRace := Admission.OrdinaryVerdicts.Reverse.CommonTid.joint_of_build
                                          builtEx hpart hmem hi (w.clock ∘ emb) tid races htidx htnum hrace
                                        if inventory : Admission.OrdinaryVerdicts.Reverse.JointWindow.indexed tid races rel = true then
                                          have window := Admission.OrdinaryVerdicts.Reverse.JointWindow.joint_of_build
                                            builtEx (w.clock ∘ emb) tid races rel inventory hpart hmem hi htidx htnum hrace hs ht hrel
                                          have _together := And.intro (And.intro _joint tidRace) window
                                          let receipt := {ret with constants := [], extracted := ret.original, primitiveValue := ret.original}
                                          let arith := ReturnJoin.Prefix.arithmetic table.valuation 23
                                          let scalar := ReturnJoin.Prefix.extend table.valuation 23 arith
                                          let extension := Admission.OrdinaryVerdicts.Reverse.Mo.withClocks ex (w.clock ∘ emb)
                                          let catEval := Admission.OrdinaryVerdicts.Reverse.algebra extension
                                          let catRoots := Admission.OrdinaryVerdicts.Reverse.JointWindow.roots tid races rel
                                          let scalarRoots := admission.slots.filter fun q =>
                                            Admission.StoreBinds.ordinals.contains q.index || Admission.DecisionBinds.ordinals.contains q.index
                                          let scalarDecls := (scalarRoots.flatMap (fun q => declarations admission.ast 56 q.term) ++
                                            receipt.slots.flatMap (fun q => declarations receipt.ast 56 q.installed) ++
                                            declarations receipt.ast 56 receipt.original).eraseDups
                                          let catDecls := (catRoots.flatMap fun r => declarations r.ast 56 r.term).eraseDups
                                          unless (scalarDecls.filter catDecls.contains).isEmpty do
                                            throw (IO.userError "scalar/CAT uninterpreted declaration overlap changed")
                                          let scalarOrdinals := scalarRoots.map Admission.Slot.index ++ receipt.slots.map ReturnJoin.Slot.absolute
                                          unless scalarOrdinals.length == 33 && scalarOrdinals == scalarOrdinals.eraseDups do
                                            throw (IO.userError "shared scalar assertion inventory")
                                          let some shadow := catRoots.find? (·.ordinal == 621) |
                                            throw (IO.userError "missing CAT shadow control")
                                          let scalarFirst := Admission.SharedAlgebra.merge (ReturnJoin.apply scalar) catEval
                                          unless !Admission.SharedAlgebra.compatible catEval scalarFirst shadow.ast 56 shadow.term do
                                            throw (IO.userError "scalar defaults silently shadowed the CAT algebra")
                                          if ct : Admission.SharedAlgebra.checkScalar scalar extension admission receipt = true then
                                            let some writeSource := WritePayload.link links.pointer payload |
                                              throw (IO.userError "shared write source attachment")
                                            if ps : ReturnJoin.Prefix.check table.valuation receipt en it checked.execution 23 arith = true then
                                              if ss : Admission.StoreBinds.check scalar admission en it payload = true then
                                                if ds : Admission.DecisionBinds.check scalar admission en it guards = true then
                                                  have hs := Admission.DecisionBinds.joint_of_selected static.link writeSource
                                                    table.valuation admission receipt en it checked.execution arith selected ps ss ds
                                                  have shared := Admission.SharedAlgebra.joint scalar extension admission receipt en it guards payload
                                                    tid races rel ct hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 window.2
                                                  let orderSlices : Admission.SharedAlgebra.OrderWindow.Slices := ⟨slices, primitive, out, ec⟩
                                                  let orderRoots := Admission.SharedAlgebra.OrderWindow.roots orderSlices
                                                  let allOrdinals := scalarOrdinals ++ (catRoots ++ orderRoots).map (·.ordinal) ++
                                                    Admission.SharedAlgebra.RfWindow.ordinals
                                                  unless allOrdinals.length == 945 && allOrdinals == allOrdinals.eraseDups &&
                                                      allOrdinals.all (· < 1315) &&
                                                      (allOrdinals.filter (fun i => 502 ≤ i && i < 1312)).isPerm (List.range' 502 810) do
                                                    throw (IO.userError "shared assertion window has missing or repeated ordinals")
                                                  if indexedOrder : Admission.SharedAlgebra.OrderWindow.indexed orderSlices = true then
                                                    have orderShared := Admission.SharedAlgebra.OrderWindow.joint scalar extension orderSlices indexedOrder
                                                      _joint.1.1.1.1 _joint.1.1.1.2 _joint.1.1.2 _joint.1.2
                                                    let merged := Admission.SharedAlgebra.apply scalar extension
                                                    if rfOk : Admission.SharedAlgebra.RfWindow.check av merged exactRf admission en it = true then
                                                      have rfHolds := Admission.SharedAlgebra.RfWindow.joint av merged exactRf admission en it rfOk
                                                        cert.1.2.2.2.2.2.1
                                                      have _expanded := And.intro (And.intro shared orderShared.2) rfHolds
                                                      let badInv := {extension with inverse := fun a => if a == 2 then 3 else extension.inverse a}
                                                      let wrong := Admission.SharedAlgebra.apply scalar badInv
                                                      let some otherRf := Admission.atSlot admission 359 |
                                                        throw (IO.userError "exact RF ordinal 359 missing")
                                                      let exchanged := {admission with slots := admission.slots.map fun q =>
                                                        if q.index == 358 then {q with term := otherRf.term} else q}
                                                      unless !Admission.SharedAlgebra.RfWindow.check av wrong exactRf admission en it &&
                                                          !Admission.SharedAlgebra.RfWindow.check av merged exactRf exchanged en it do
                                                        throw (IO.userError "RF atlas accepted a different selector or wrong installed tree")
                                                      let prior : Admission.SharedAlgebra.CommonWindow.Prior :=
                                                        ⟨admission, receipt, tid, races, rel, orderSlices, exactRf⟩
                                                      if commonOk : Admission.SharedAlgebra.CommonWindow.check scalar extension
                                                          sk.shape mem inputs prior en it = true then
                                                        have common := Admission.SharedAlgebra.CommonWindow.joint
                                                          scalar extension sk.shape mem inputs prior en it commonOk
                                                        checkCommonControls scalar extension inputs prior en it
                                                        let a := Admission.SharedAlgebra.CommonWindow.apply scalar extension
                                                        if supportOk : Admission.SharedAlgebra.BindSupport.check sk mem a inputs prior en it = true then
                                                          have support := Admission.SharedAlgebra.BindSupport.joint
                                                            sk mem a inputs prior en it common supportOk
                                                          checkBindSupportControls a inputs prior en it
                                                          checkBinaryPowers static.dependencies a inputs prior en it support
                                                        else throw (IO.userError "scoped BindLet support attachment or truth")
                                                      else throw (IO.userError "Common attachment or prior-root preservation")
                                                    else throw (IO.userError "exact RF attachment or compatibility at 358–359")
                                                    let shifted := {out with queue := {out.queue with memory :=
                                                      {out.queue.memory with start := out.queue.memory.start + 1}}}
                                                    unless !Admission.SharedAlgebra.OrderWindow.indexed {orderSlices with exportHb := shifted} do
                                                      throw (IO.userError "shared order inventory accepted shifted HB export")
                                                  else throw (IO.userError "shared order window inventory")
                                                else throw (IO.userError "shared decision binds")
                                              else throw (IO.userError "shared store binds")
                                            else throw (IO.userError "shared return prefix")
                                          else throw (IO.userError "shared scalar compatibility")
                                          let withoutE4 := tid.cat.entries.filter fun r => r.key != "tid" || r.fromAid != 4
                                          let repeated := tid.cat.entries ++ Admission.OrdinaryVerdicts.Reverse.CommonTid.roots tid.cat
                                          let missing := {tid with cat := {tid.cat with entries := withoutE4}}
                                          let duplicate := {tid with cat := {tid.cat with entries := repeated}}
                                          unless !Admission.OrdinaryVerdicts.Reverse.JointWindow.indexed missing races rel &&
                                              !Admission.OrdinaryVerdicts.Reverse.JointWindow.indexed duplicate races rel do
                                            throw (IO.userError "joint ordinal inventory accepted omission or duplicate")
                                        else throw (IO.userError "joint ordinal inventory")
                                        match hrel : raceView.relation "ub" (wireName "race") with
                                        | none => throw (IO.userError "missing race relation")
                                        | some r =>
                                          let x := Admission.OrdinaryVerdicts.Reverse.Mo.withClocks ex (w.clock ∘ emb)
                                          let some cell := r.cells.find? (fun c => c.ends == (1,2)) |
                                            throw (IO.userError "race mutation cell missing")
                                          let flipped := {cell with bit := !cell.bit}
                                          let cells := r.cells.map fun c => if c.ends == cell.ends then flipped else c
                                          let changed := {r with cells := cells, returned := some [(1,2)]}
                                          let relations := raceView.relations.map fun v =>
                                            if v.keys == r.keys then changed else v
                                          let changedView := {raceView with raceFree := false, relations := relations}
                                          unless !cell.bit && !Extraction.cellCheck raceView races x flipped &&
                                              Extraction.sourceReport η emb races x == some [] &&
                                              r.returned == some [] && raceView.raceFree &&
                                              Projected.checkExecution changedView &&
                                              !Extraction.check changedView races x changed η emb do
                                            throw (IO.userError "changed race readout was not rejected by source agreement")
                                          if hread : Extraction.check raceView races x r η emb = true then
                                            have threads : checkThreads η = true := by
                                              simp only [Admission.OrdinaryVerdicts.Reverse.CommonTid.checkPartition,
                                                Bool.and_eq_true] at hpart
                                              exact hpart.2
                                            have extracted := Extraction.joint_of_build builtEx threads
                                              hmem hi (w.clock ∘ emb) races raceView r hrace hrel hread
                                            have _together := And.intro _joint (And.intro tidRace extracted)
                                            pure ()
                                          else throw (IO.userError "race extraction source correspondence")
                                      else throw (IO.userError "Common TID literal or typed endpoint")
                                    else throw (IO.userError "Common TID queue attachment")
                                  else throw (IO.userError "race/conflict inventory or dependency wiring")
                                else throw (IO.userError "race/conflict location domain")
                              else throw (IO.userError "pinned source thread partition")
                            else throw (IO.userError "release-sequence grids or dependency wiring")
                          else throw (IO.userError "release-sequence source tail cut")
                        else throw (IO.userError "release-sequence source selector")
                      else throw (IO.userError "ECO dependency classification")
                    else throw (IO.userError "ECO grid or dependency inventory")
                  else throw (IO.userError "builtin HB export grid or operand")
                else throw (IO.userError "builtin HB export source cut")
              else throw (IO.userError "raw source and installed primitive order cells differ")
            else throw (IO.userError "primitive order grid or queue attachment")
          else throw (IO.userError "joint reverse CAT and Common clock checks")
        else throw (IO.userError "local SC/fence classification")
      else throw (IO.userError "ordinary reindex support")
    else throw (IO.userError "ordinary source binding cells")
  else throw (IO.userError "ordinary verdict receipt")
  let diag (r : Admission.OrdinaryVerdicts.Row) := r.ends == ("atomic2",0,0)
  let live (r : Admission.OrdinaryVerdicts.Row) := r.ends == ("sb_rf",0,1)
  let drop := {vr with rows := vr.rows.filter fun r => !diag r}
  let wrong := {vr with rows := vr.rows.map fun r => if diag r then {r with ordinal := r.ordinal + 1} else r}
  let wrongTerm := {vr with rows := vr.rows.map fun r => if diag r then {r with rootTerm := r.rootTerm + 1} else r}
  let noClock := {vr with rows := vr.rows.map fun r => if live r then {r with leftClock := none} else r}
  unless !Admission.OrdinaryVerdicts.checkRows full allEnum ei drop &&
      !Admission.OrdinaryVerdicts.checkRows full allEnum ei wrong &&
      !Admission.OrdinaryVerdicts.checkRows full allEnum ei wrongTerm &&
      !Admission.OrdinaryVerdicts.checkValues eco et hr cq noClock do
    throw (IO.userError "ordinary verdict negative controls")
  let wrongFence := {η with set := fun s v => (s == .f && v == emb 1) || η.set s v}
  unless Admission.OrdinaryVerdicts.emptyScFence η && !Admission.OrdinaryVerdicts.emptyScFence wrongFence do
    throw (IO.userError "ordinary verdict local SC/fence control")
  let sourceOk := Admission.CohProjection.check links.exactLink eco ee ei ea eiData et hr
  let supports := Cat.RC11.CoherenceSupport.check emb cq.env η
  if hs : supports = true then
    if hc : sourceOk = true then
      have _localCoh := Admission.CohProjection.local_coherence_of_check links.exactLink eco ee ei ea
        eiData et hr cq built hc emb η (Cat.RC11.CoherenceSupport.of_check hs)
      pure ()
    else throw (IO.userError "ECO coherence from installed roots")
  else
    for i in Cat.vertices Branch.Rows do
      unless cq.env.active i == η.active (emb i) do
        throw (IO.userError s!"local activity differs at Event {i.val}")
      if cq.env.active i then
        for s in Cat.RC11.coherenceSets do
          unless cq.env.set s i == η.set s (emb i) do
            throw (IO.userError s!"local coherence set {repr s} differs at Event {i.val}")
        for j in Cat.vertices Branch.Rows do
          if cq.env.active j then
            for r in Cat.RC11.coherenceRelations do
              unless cq.env.rel r i j == η.rel r (emb i) (emb j) do
                throw (IO.userError s!"local coherence relation {repr r} differs at ({i.val},{j.val})")
    throw (IO.userError "local coherence dependency support")
  let onlyInactiveOrVisible := {η' with visible := (fun v => !η'.visible v), rel :=
    (fun r i j => if i == renumber (emb 4) then !η'.rel r i j else η'.rel r i j)}
  unless Cat.RC11.CoherenceSupport.check (emb.trans renumber) cq.env onlyInactiveOrVisible do
    throw (IO.userError "inactive edges or visibility spuriously constrained coherence support")
  let changedPo := {η with rel := fun r i j => match r with
    | .po => if i == emb 1 && j == emb 2 then !η.rel .po i j else η.rel .po i j
    | _ => η.rel r i j}
  if Cat.RC11.CoherenceSupport.check emb cq.env changedPo then
    throw (IO.userError "changed active po cell passed coherence support")
  -- Synthetic negative control only: flip the captured application bit while
  -- preserving the endpoint terms and the installed equation receipt.
  let flipped := {e with relations := e.relations.map fun rel =>
    if rel.keys == ("extra", wireName "same_loc") then
      {rel with cells := rel.cells.map fun x => if x.ends == cell.ends then {x with bit := !x.bit} else x}
    else rel}
  unless (sample {m with executions := [flipped]}).isNone do
    throw (IO.userError "accepted a flipped installed same_loc bit")
  -- Keep the metadata, slots and RHS, but substitute the reverse application's term.
  let some reversed := locations.entries.find? (fun p => p.ends == (1,2)) |
    throw (IO.userError "missing reverse same_loc equation")
  let rhs := SameLocation.inside 2 1
  unless decide (SameLocation.formula locations.ast 8 cell.term = some (.equal (.loc 2 1) rhs)) &&
      decide (SameLocation.formula locations.ast 8 reversed.term = some (.equal (.loc 1 2) rhs)) do
    throw (IO.userError "same_loc control did not isolate the ordered LHS")
  let misjoined := {locations with entries := locations.entries.map fun p =>
    if p.ends == cell.ends then {p with term := reversed.term} else p}
  unless SameLocation.joins mem misjoined && (SameLocation.link target misjoined).isNone do
    throw (IO.userError "same_loc misjoin did not pass inventory and fail exact linking")
  let _unique := k.bijective
  let _agrees := checked.agrees (g.rankVertex a.guardRank)
  unless idMap k.bindings == [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5)] &&
      (Cat.vertices (Preexec.ids (TypedBranch.Prefixed.Chain.Generic.preexec a loc 22)).length).map
       (k.observedAt checked.execution) == [.unspecifiedCreate,.write 17,.read 17,.write 23,.inactive,.read 23].map some do
    throw (IO.userError "captured chain: observed roles/activity/operands")
  -- Static renumbering is a synthetic control; the model receipt is unchanged.
  let f (id : Nat) := 100 + 3 * id
  let edges := List.map fun (x,y) => (f x,f y)
  let named := { u with
    rows := u.rows.map (fun row => {row with id := f row.id})
    initial := u.initial.map f
    ordinary := u.ordinary.map f
    rawPo := edges u.rawPo
    rawCtrl := edges u.rawCtrl
    po := edges u.po
    asw := edges u.asw
    ctrl := edges u.ctrl }
  let some mapped := TypedBranch.Prefixed.Chain.Generic.Receipt.checkStatic g named
      ((es.map fun site => {site with aid := f site.aid}).reverse) |
    throw (IO.userError "captured chain: rejected consistent static renumbering")
  unless idMap mapped.bindings == (idMap k.bindings).map (fun (x,y) => (f x,y)) do
    throw (IO.userError "captured chain: renumbered ID map")
  let bad := es.map (fun s => if s.aid == store.aid then {s with aid := 99} else s)
  unless (TypedBranch.Prefixed.Chain.Generic.Receipt.checkStatic g u bad).isNone do
    throw (IO.userError "captured chain: accepted bad action ID")
  let some guardId := k.upstreamId (g.rankVertex a.guardRank) | throw (IO.userError "mapped load")
  let some readout := e.readout guardId "primitive" | throw (IO.userError "captured primitive")
  let some (_, [arg]) := e.ast.app readout.value | throw (IO.userError "captured numeral")
  -- Synthetic negative: keep the typed AST and graph/ordinal links, but stale the numeral.
  let mutated := {e with ast.terms := e.ast.terms.set! arg (.int 18)}
  let stale := {m with executions := [mutated]}
  unless Projected.check stale en cat deps u && (sample stale).isNone do
    throw (IO.userError "captured chain: stale operand control did not isolate alignment")

#eval show IO Unit from do
  let input ← fixture "typed"
  let some c := TypedBranch.decode input | throw (IO.userError "typed capture")
  let .ok u := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton")
  let some sites := decode (← fixture "provenance") | throw (IO.userError "source occurrences")
  let runtime ← IO.Process.output {cmd := "gzip", args := #["-dc",
    "benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz"]}
  let .ok doc := Codec.WellFormed.parseDocument runtime.stdout | throw (IO.userError "runtime")
  unless runtime.exitCode == 0 && doc.commit == TypedProfile.commit do throw (IO.userError "runtime pin")
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  let some p := TypedBranch.Initialized.prepare c doc.file seed ∅ 256 20 21 22 |
    throw (IO.userError "certified initialization")
  checkPrefixed p
  let some k := check c (TypedBranch.Initialized.SlotRun.observations p.slot p.createId p.storeId)
    p.first u sites | throw (IO.userError "source certificate")
  let some m := Projected.decode (← fixture "projected") | throw (IO.userError "projection")
  let some g := m.executions.head? | throw (IO.userError "projected execution")
  checkCapturedChain p u sites m
  unless p.pin && p.roles k.bindings && p.edges k.bindings g do throw (IO.userError "selected roles or edges")
  let swapped := k.bindings.map fun (e,t) =>
    ({e with aid := if e.aid == 3 then 4 else if e.aid == 4 then 3 else e.aid},t)
  let stale := {g with relations := g.relations.map fun r =>
    if r.keys == ("core",wireName "rf") then {r with returned := some [(1,2),(5,3)]} else r}
  let noInitial := {g with active := g.projected}
  unless !p.roles swapped && !p.edges k.bindings stale && !p.edges k.bindings noInitial do
    throw (IO.userError "selected comparison accepted changed roles or graph")
  checkCut p k [1,2,4] 2 23
  -- Change only the test literal, re-run typed selection and Raw initialization,
  -- and recheck static source identity. No false-arm model receipt is inferred.
  let [a,b,c] := input.splitOn "($iv 17)" | throw (IO.userError "alternate comparison splice")
  let some other := TypedBranch.decode (a ++ "($iv 17)" ++ b ++ "($iv 18)" ++ c) |
    throw (IO.userError "alternate typed capture")
  let some p' := TypedBranch.Initialized.prepare other doc.file seed ∅ 256 20 21 22 |
    throw (IO.userError "alternate initialization")
  let some k' := check other (TypedBranch.Initialized.SlotRun.observations p'.slot p'.createId p'.storeId)
    p'.first u sites | throw (IO.userError "alternate source certificate")
  checkCut p' k' [1,3,4] 3 31
