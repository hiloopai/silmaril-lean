module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Check.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Scoped.GuardValue.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.Scoped.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Inline.Defs
meta import Silmaril.Cerberus.Codec.WellFormed.Defs

open Silmaril.Cerberus Bmc.GlobalScalarInit
open TypedBranch.Continuation TypedBranch.Skeleton
open TypedBranch.Prefixed.Chain.Producer (Tables walkWithSuffix walkComputedSuffix walkSourceInline walkDerivedCache)
open Bmc.Preexec.ActionMap (Row)

private meta def fixture (kind : String) :=
  IO.FS.readFile s!"tests/cerberus/fixtures/global-reader-branch-{kind}-v1.sexp"

private meta def checkAligned (s : Scope) (body : Body) (po : Bmc.Preexec.Edges) : IO Unit := do
  match he : eval s 128 [] body, ht : Order.resolve s 128 [] body, hc : ActionCache.derive s 128 [] body with
  | some e, some tree, some cache =>
    if nd : tree.plan.ids.Nodup then
      have _proved := ActionCache.replay_derived s 128 [] body e tree cache he ht hc nd
      unless (tree.replay cache.cache).any (fun p => p.po == po && p.ids == e.actions.map Prod.fst) do
        throw (IO.userError "same-fuel replay")
    else throw (IO.userError "reader emission collision")
  | _, _, _ => throw (IO.userError "independent source traversals")

#eval show IO Unit from do
  let some c := TypedBranch.decode (← fixture "typed") | throw (IO.userError "typed source")
  let some es := decode (← fixture "provenance") | throw (IO.userError "leaf provenance")
  let some projected := Projected.decode (← fixture "projected") | throw (IO.userError "model receipt")
  let some it := projected.executions.head? | throw (IO.userError "model sample")
  let reader := es.filter (fun e => e.identity.root == .reader && e.identity.key == c.projection.reader.key)
  let emitted := fun i => (reader.find? fun e => e.uid == i).map Emission.aid
  let control := c.reader.result.control
  unless control.runLabel.key == control.saveLabel.key do throw (IO.userError "saved label")
  -- Administrative UID keys are synthetic; their stored bodies are produced
  -- by the scoped source registration, not supplied from the test.
  let uid := fun p =>
    let known := ([([0,1,0,1],19),([1],73)] ++ reader.map (fun (e : Emission) => (e.identity.path,e.uid))).lookup p
    some (known.getD (10000 + p.foldl (fun n i => n * 16 + i) 1))
  let some entries := Inline.reader uid true 128 [] c.reader.source | throw (IO.userError "source registration")
  let inline := entries.lookup
  let .mk _ (.pure (.mk _ (.loaded .integer) (.call (.sym conv) [_, .mk _ _ (.sym arg)]))) := entries.run |
    throw (IO.userError "run substitution should retain the source conversion")
  let .mk _ (.pure (.mk _ (.loaded .integer) (.undef _ .UB088_reached_end_of_function))) := entries.save |
    throw (IO.userError "save substitution should retain the fallback")
  unless conv.key == control.converter.key && arg.key == control.argument.key do
    throw (IO.userError "wrong source substitution")
  -- Synthetic isolated frame: both bad inputs have the same saved source.
  let pair (label : Sym) (args : List TypedProfile.Pure) : Body :=
    .mk [] (.sseq (BodyRead.Wrapper.discard []) (.mk [] (.run () label args)) (control.save (.loaded .integer)))
  let register (body : Body) := Inline.build (fun p => if p == [0] then some 19 else some 73) true 8 [] body [0] [1]
  let args := [control.conversion .ctype (.loaded .integer)]
  unless (register (pair control.runLabel args)).isSome && (register (pair control.runLabel [])).isNone &&
      (register (pair c.projection.global.name args)).isNone do
    throw (IO.userError "label/arity controls")
  let condition (b : Bool) : Bmc.CoreAdapter.Path → TypedProfile.Pure → Option Bool :=
    fun p _ => if p == [0,0,1,1] then some b else none
  let tables : Tables := ⟨uid,emitted,fun _ => none⟩
  let scope (b : Bool) := tables.scope inline (condition b)
  let some guardId := (scope true).leaf c.reader.guardPath | throw (IO.userError "guard leaf")
  let some field := it.readout guardId "primitive" | throw (IO.userError "guard readout")
  let some (_, [arg]) := it.ast.app field.value | throw (IO.userError "guard constructor")
  unless Projected.matchesAst it field.value (ExactRf.ctor ExactRf.vint "specified_Int" [.ref .int arg]) do
    throw (IO.userError "guard constructor type")
  let some z := Projected.integerValue it arg | throw (IO.userError "guard numeral")
  let b := z == c.reader.compare
  let some out := eval (scope b) 128 [] c.reader.source | throw (IO.userError "source traversal")
  let readerIds := reader.map Emission.aid
  let observed := (Projected.activeIds it).filter readerIds.contains
  unless out.drop && out.actions.map Prod.fst == readerIds &&
      (out.actions.filterMap fun (i,b) => if b then some i else none) == observed do
    throw (IO.userError "candidate reader activity disagrees with capture")
  let some chain := TypedBranch.Prefixed.Chain.check c.projection 0 | throw (IO.userError "empty chain")
  let .ok skeleton := Branch.SkeletonV1.decode (← fixture "skeleton") | throw (IO.userError "skeleton")
  let po := Projected.restrict readerIds skeleton.rawPo
  checkAligned (scope b) c.reader.source po
  checkAligned (scope (!b)) c.reader.source po
  let some derived := walkDerivedCache tables (condition b) true 128 chain.body.spine |
    throw (IO.userError "derived reader output")
  -- Build the map from independently observed leaf emissions and the
  -- pinned initial/current TIDs, not the skeleton projection's rows.
  let globalEmit p := ((es.find? fun e => e.identity.root == .initializer &&
    e.identity.key == c.projection.global.name.key && e.identity.path == p)).map Emission.aid
  let some alloc := globalEmit (Stage.path .create) | throw (IO.userError "allocation emission")
  let some store := globalEmit (Stage.path .store) | throw (IO.userError "initializer store emission")
  let some seed := Bmc.GlobalScalarInit.MapWrites.initializer globalEmit (-1) 0 |
    throw (IO.userError "initializer map writes")
  let some tree := Order.resolve (scope b) 128 [] c.reader.source | throw (IO.userError "map-write reader tree")
  let some table := ActionCache.derive (scope b) 128 [] c.reader.source | throw (IO.userError "map-write cache")
  let some finalMap := MapWrites.replay 0 table.cache seed tree | throw (IO.userError "reader map writes")
  let m := Bmc.Preexec.ActionMap.Writes.roles finalMap
  unless m alloc == some ⟨alloc,-1⟩ && m store == some ⟨store,0⟩ &&
      skeleton.rows.all (fun a => m a.id == some ⟨a.id,a.thread⟩) do
    throw (IO.userError "map roles disagree with receipt")
  let runtime ← IO.Process.output {cmd := "gzip", args := #["-dc",
    "benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz"]}
  let .ok doc := Codec.WellFormed.parseDocument runtime.stdout | throw (IO.userError "runtime")
  unless runtime.exitCode == 0 && doc.commit == TypedProfile.commit do throw (IO.userError "runtime pin")
  -- Synthetic fresh keys, not observed SSA IDs. Runtime function bodies
  -- come from the existing pinned Core document, not taint summaries.
  let encode := fun (p : List Nat) => p.foldr (fun x k => Nat.pair x k + 1) 0
  let rename : TypedBranch.Taint.Inline.OccurrenceRename := fun e p binder x =>
    some ⟨⟨[99]⟩,Nat.pair (encode e) (Nat.pair (encode p) (encode binder)),x.description⟩
  let expand := TypedBranch.Taint.Inline.expand c.projection.file doc.file rename (fun _ _ => true) 64
  let preOrderMap := Bmc.Preexec.ActionMap.Writes.install seed (MapWrites.first 0 tree)
  let taintScope : TypedBranch.Taint.Scope :=
    ⟨scope b,table.cache,Bmc.Preexec.ActionMap.Writes.roles preOrderMap,fun _ => none⟩
  let taintEnv := TypedBranch.Taint.globals [c.projection.global.name]
  let taint (s : TypedBranch.Taint.Scope) := TypedBranch.Taint.walkWith s expand 128 [] taintEnv c.reader.source
  let some raw := taint taintScope | throw (IO.userError "source taint walk with reconstructed calls")
  let some cmp@(.mk _ (.bound cmpBody)) := Inline.seqAt [0,0,0] c.reader.source |
    throw (IO.userError "comparison source")
  let some (inner,zero,[lhs₂,rhs₂,left₂,right₂]) := TypedBranch.equality c.reader.integerConverter cmpBody |
    throw (IO.userError "comparison to zero")
  let some (_,literal,[lhs₁,rhs₁,left₁,right₁]) := TypedBranch.equality c.reader.integerConverter inner |
    throw (IO.userError "comparison to literal")
  let some compared := TypedBranch.Taint.walkWith taintScope expand 128 [0,0,0] taintEnv cmp |
    throw (IO.userError "comparison inline taint")
  let some innerEval := TypedBranch.Taint.walkWith taintScope expand 128 [0,0,0,0,0,0] taintEnv inner |
    throw (IO.userError "inner comparison inline taint")
  let literalsClean := [zero,literal].all fun x =>
    (TypedBranch.Taint.walkWith taintScope expand 128 [] taintEnv x).any (·.atoms.isEmpty)
  -- `Eunseq` unions before the tuple patterns run; the operand is clean
  -- in isolation, but both bound slots inherit the union.
  unless literalsClean && innerEval.atoms == [guardId] && compared.atoms == [guardId] &&
      [lhs₁,rhs₁,left₁,right₁,lhs₂,rhs₂,left₂,right₂].all (fun x => compared.env x.key == some [guardId]) do
    throw (IO.userError "literal/load comparison binder taints")
  let runOccurrence := [0,1,0,1,0]
  let .mk _ (.pure returnCall) := entries.run | throw (IO.userError "expanded return source")
  let some (.mk _ _ (.case_ _ ((.mk _ (.ctor .specified [.mk _ (.base (some fresh,_))]),_) :: _))) :=
      expand runOccurrence [] returnCall | throw (IO.userError "expanded return converter")
  let some resultId := (scope b).leaf c.reader.resultPath | throw (IO.userError "final read emission")
  unless raw.env fresh.key == some [resultId] do
    throw (IO.userError "return converter alpha-bound taint missing")
  let missingRename := fun e p k x => if e == runOccurrence then none else rename e p k x
  let missing := TypedBranch.Taint.Inline.expand c.projection.file doc.file missingRename (fun _ _ => true) 64
  unless (TypedBranch.Taint.walkWith taintScope missing 128 [] taintEnv c.reader.source).isNone do
    throw (IO.userError "missing occurrence binder accepted")
  let cleanInt : TypedProfile.Pure := .mk [] (.object .integer) (.val (.object (.integer 0)))
  let changed := fun e p x => match x with
    | .mk ann ty (.call (.sym f) [t,_]) =>
      if f.key == c.reader.integerConverter.key then expand e p (.mk ann ty (.call (.sym f) [t,cleanInt]))
      else expand e p x
    | _ => expand e p x
  unless raw.deps.ctrl == skeleton.rawCtrl && raw.deps.addr.isEmpty && raw.deps.data.isEmpty &&
      (taint {taintScope with source := scope (!b)}).any (fun a => a.deps == raw.deps) &&
      (TypedBranch.Taint.walkWith taintScope changed 128 [] taintEnv c.reader.source).any
        (fun a => a.deps.ctrl.isEmpty) do
    throw (IO.userError "raw taint candidates or synthetic taint control")
  -- Synthetic nonempty global taint: the pin's coarse tuple pattern
  -- distributes the whole set to both the pointer and value binders.
  let seeded := TypedBranch.Taint.put taintEnv c.projection.global.name [alloc]
  let some extra := TypedBranch.Taint.walkWith taintScope expand 128 [] seeded c.reader.source |
    throw (IO.userError "seeded address/data taint")
  let some yesId := (scope b).leaf c.reader.yesPath | throw (IO.userError "yes emission")
  let some noId := (scope b).leaf c.reader.noPath | throw (IO.userError "no emission")
  unless extra.deps.addr == readerIds.map (alloc, ·) && extra.deps.data == [(alloc,yesId),(alloc,noId)] do
    throw (IO.userError "seeded address/data candidates")
  let some bounds := TargetBounds.decode (← fixture "bounds") | throw (IO.userError "target bounds")
  unless TargetBounds.queueMatches bounds && bounds.min.term == TargetBounds.lower && bounds.max.term == TargetBounds.upper do
    throw (IO.userError "signed target bound terms")
  let lo := TargetBounds.low
  let hi := TargetBounds.high
  let buildFromRead := TypedBranch.Prefixed.Chain.Producer.Scoped.buildFromRead chain.body.spine
      ⟨tables,globalEmit,true,expand⟩ 128 lo hi
  let some joined := buildFromRead (.specified z) | throw (IO.userError "read-derived scoped projection")
  let k := c.reader.compare
  let other := if k = hi then k-1 else k+1
  let some equal := buildFromRead (.specified k) | throw (IO.userError "equal guard control")
  let some unequal := buildFromRead (.specified other) | throw (IO.userError "unequal guard control")
  let some l := (scope true).leaf c.reader.yesPath | throw (IO.userError "left leaf")
  let some r := (scope true).leaf c.reader.noPath | throw (IO.userError "right leaf")
  unless equal.reader.actions.contains (l,true) && equal.reader.actions.contains (r,false) &&
      unequal.reader.actions.contains (l,false) && unequal.reader.actions.contains (r,true) &&
      (buildFromRead (.specified (hi+1))).isNone do
    throw (IO.userError "specified/range guard controls")
  let input := joined.raw
  let proj := joined.projected
  unless joined.reader == derived && input.deps == raw.deps && input.prod == skeleton.rawPo &&
      proj.initial.map Row.id == skeleton.initial && proj.ordinary.map Row.id == skeleton.ordinary &&
      proj.po == skeleton.po && proj.asw == skeleton.asw && proj.deps.ctrl == skeleton.ctrl do
    throw (IO.userError "scoped mk_preexec receipt comparison")
  -- Synthetic parallelism hidden in a virtual run child. A source-only
  -- scan of the unexpanded procedure would miss this occurrence.
  let forked := { scope b with inline := fun i =>
    if i == entries.runUid then some (.mk [] (.par [entries.run])) else inline i }
  unless ParentScope.spawns forked 128 [] c.reader.source == some [[0,1,0,1,0]] &&
      (ParentScope.check c.projection.global.shape forked 128 [] c.reader.source).isNone &&
      (Order.resolve forked 128 [] c.reader.source).isNone do
    throw (IO.userError "virtual parallel scope accepted")
  let some composed := walkWithSuffix tables inline (condition b) 128 po chain.body.spine |
    throw (IO.userError "prefix-suffix producer composition")
  unless composed.actions == out.actions && composed.po == po do throw (IO.userError "composed output")
  -- No order-tree read requirements were used to construct the cache.
  let cache := table.cache
  let t := { tables with children := cache }
  let some computed := walkComputedSuffix t inline (condition b) 128 chain.body.spine |
    throw (IO.userError "computed reader order")
  unless computed.po == po && computed.actions == out.actions &&
      walkSourceInline t (condition b) true 128 chain.body.spine == some computed &&
      derived == computed do
    throw (IO.userError "computed exact reader slice")
  let collided := { tables with uid := fun p => if p.isEmpty then uid [0] else uid p }
  unless (walkDerivedCache collided (condition b) true 128 chain.body.spine).isNone do
    throw (IO.userError "duplicate expanded UID accepted")
  let some corruptUid := uid [0] | throw (IO.userError "missing left child UID")
  let some ids := cache corruptUid | throw (IO.userError "missing left child cache")
  let broken := { t with children := fun i => if i == corruptUid then some ids.reverse else cache i }
  unless (walkComputedSuffix broken inline (condition b) 128 chain.body.spine).isNone &&
      (walkComputedSuffix t inline (condition (!b)) 128 chain.body.spine).any (fun o => o.po == po) do
    throw (IO.userError "stale cache or guard-dependent raw order")
  -- Synthetic opposite arm and missing run expansion. The drop bit is the
  -- same on both arms, and the inactive event still occurs in the action list.
  unless eval (scope false) 128 [] c.reader.source == some ⟨[(2,true),(3,false),(4,true),(5,true)],true⟩ &&
      (eval {scope true with inline := fun i => if i == 19 then none else inline i} 128 [] c.reader.source).isNone do
    throw (IO.userError "opposite condition or missing run UID")

-- Taint atoms are sorted/deduplicated, but products and dependency unions
-- retain order and repetitions from their input arm/candidate lists.
#guard
  let atoms := TypedBranch.Taint.union [9,2] [2,3]
  let edges := cartesian atoms [12,14,12]
  atoms == [2,3,9] && edges ==
    [(9,12),(9,14),(9,12),(3,12),(3,14),(3,12),(2,12),(2,14),(2,12)] &&
    (TypedBranch.Taint.append ⟨[],[],[(2,14)]⟩ ⟨[],[],[(2,14)]⟩).ctrl == [(2,14),(2,14)]

-- Synthetic phase-order control: 91 is initially negative, is promoted by
-- the inner strong sequence, then appears in the outer weak cross-product.
#guard
  let l := Order.Tree.seq .strong 3 4 (.leaf 91 false) (.leaf 8 false)
  let t := Order.Tree.seq .weak 1 2 l (.join (.leaf 40 true) (.leaf 13 false))
  let cache := fun i => [(1,[91,8]),(2,[40,13]),(3,[91]),(4,[8])].lookup i
  (t.replay cache).any (fun out => out.po == [(91,13),(91,40),(91,8)] && out.positive == [91,40])
