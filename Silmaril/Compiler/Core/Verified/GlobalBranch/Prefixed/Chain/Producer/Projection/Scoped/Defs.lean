module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.Scoped.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.Scoped

open CoreAdapter Continuation

/-- Supplies outside the scoped producer. The caller provides occurrence
UIDs and singleton action emissions, evaluated conditions, and the pure
occurrence expansions. The incoming `tables.children` is not used. -/
structure Inputs where
  tables : Tables
  globalEmit : Path → Option Nat
  condition : Path → TypedProfile.Pure → Option Bool
  underLimit : Bool
  pureExpand : Path → Path → TypedProfile.Pure → Option TypedProfile.Pure

/-- Expose the stages separately: guarded reader inventory and order, pre-projection
dependencies, and the final `mk_preexec` result with the established scope. -/
structure Result (p : TypedProfile.FileProjection) (fuel : Nat) (source : Body) where
  scope : Scope
  cache : ActionCache.Table
  tree : Order.Tree
  reader : Output
  raw : Preexec.ActionMap.Input
  preOrderMap : Preexec.ActionMap.Writes.Map
  finalMap : Preexec.ActionMap.Writes.Map
  taint : Taint.Output
  projected : Preexec.ActionMap.Projected
  closed : ParentScope.check p.global.shape scope fuel [] source = some ParentScope.initial
  replayed : tree.replay cache.cache = some tree.plan
  readerIds : reader.ids = tree.plan.ids
  readerPo : reader.po = tree.plan.po
  projectedBy : Preexec.ActionMap.project (Preexec.ActionMap.Writes.roles finalMap)
    ParentScope.initial.parents (-1) raw.actions raw.prod raw.deps = some projected
  noAsw : projected.asw = []
  evaluated : Eval
  eval_eq : eval scope fuel [] source = some evaluated
  resolve_eq : Order.resolve scope fuel [] source = some tree
  readerActions : reader.actions = evaluated.actions

@[expose] def Result.taintScope {p fuel source} (o : Result p fuel source) : Taint.Scope :=
  ⟨o.scope,o.cache.cache,Preexec.ActionMap.Writes.roles o.preOrderMap,fun _ => none⟩

/-- Operational data retained at the boundary of the producer, without a
comparison to any ranked inventory. -/
structure Origin {p fuel source} (a : Inputs) (o : Result p fuel source) : Prop where
  registered : ∃ inline, o.scope = a.tables.scope inline a.condition
  rawInput : ∃ i j, a.globalEmit (Stage.path .create) = some i ∧
    a.globalEmit (Stage.path .store) = some j ∧ i ∉ o.reader.ids ∧ j ∉ o.reader.ids ∧
    o.raw = readerInput [⟨i,-1⟩,⟨j,0⟩] [(i,j)] o.reader 0 o.taint.deps
  derivedCache : ActionCache.derive o.scope fuel [] source = some o.cache
  distinct : o.tree.plan.ids.Nodup
  mapReplay : ∃ seed, GlobalScalarInit.MapWrites.initializer a.globalEmit (-1) 0 = some seed ∧
    MapWrites.replay 0 o.cache.cache seed o.tree = some o.finalMap
  preOrder : ∃ seed, GlobalScalarInit.MapWrites.initializer a.globalEmit (-1) 0 = some seed ∧
    o.preOrderMap = Preexec.ActionMap.Writes.install seed (MapWrites.first 0 o.tree)
  taintReplay : Taint.walkWith o.taintScope a.pureExpand fuel [] (Taint.globals [p.global.name]) source = some o.taint

theorem Origin.rawOrder {p fuel source} {a : Inputs} {o : Result p fuel source} (h : Origin a o) :
    ∃ i j, a.globalEmit (Stage.path .create) = some i ∧ a.globalEmit (Stage.path .store) = some j ∧
    o.raw.prod = (readerInput [⟨i,-1⟩,⟨j,0⟩] [(i,j)] o.reader 0 o.taint.deps).prod := by
  obtain ⟨i,j,hi,hj,_,_,he⟩ := h.rawInput
  exact ⟨i,j,hi,hj,congrArg Preexec.ActionMap.Input.prod he⟩

/-- The parameter-free, single-global `do_file` slice. Compute source inline
registration, the full guarded body and cache, and resolved order. The
initializer's only internal edge is allocation-to-explicit-store. Read raw
function taint from the pre-reader-order map, then project through the
post-order map. No receipt relation or parent table is an input. -/
def buildChecked {p loc marker ci source raw budget rows}
    (c : Spine p loc marker ci source raw budget rows) (a : Inputs) (fuel : Nat) :
    Option {o : Result p fuel source // Origin a o} := do
  let entries ← Inline.reader a.tables.uid a.underLimit fuel c.readerPath c.reader.source
  let s := a.tables.scope entries.lookup a.condition
  let ⟨tree,ht⟩ ← (Order.resolve s fuel [] source).attach
  let ⟨evaluated,he⟩ ← (eval s fuel [] source).attach
  let ⟨cache,hc⟩ ← (ActionCache.derive s fuel [] source).attach
  if nd : tree.plan.ids.Nodup then
    let proof := ActionCache.replay_derived s fuel [] source evaluated tree cache he ht hc nd
    let reader : Output := ⟨evaluated.actions,tree.plan.po⟩
    let ⟨aId,ha⟩ ← (a.globalEmit (Stage.path .create)).attach
    let ⟨bId,hb⟩ ← (a.globalEmit (Stage.path .store)).attach
    let ⟨fresh⟩ ← if hf : aId ∉ tree.plan.ids ∧ bId ∉ tree.plan.ids then some (PLift.up hf) else none
    let tid := ParentScope.initial.current
    let ⟨seed,hseed⟩ ← (GlobalScalarInit.MapWrites.initializer a.globalEmit (-1) tid).attach
    let preOrder := Preexec.ActionMap.Writes.install seed (MapWrites.first tid tree)
    let taintScope : Taint.Scope := ⟨s,cache.cache,Preexec.ActionMap.Writes.roles preOrder,fun _ => none⟩
    let ⟨deps,hdeps⟩ ← (Taint.walkWith taintScope a.pureExpand fuel [] (Taint.globals [p.global.name]) source).attach
    let ⟨m,hm⟩ ← (MapWrites.replay tid cache.cache seed tree).attach
    let input := readerInput [⟨aId,-1⟩,⟨bId,tid⟩] [(aId,bId)] reader tid deps.deps
    let ⟨o,hp⟩ ← (Preexec.ActionMap.project (Preexec.ActionMap.Writes.roles m)
      ParentScope.initial.parents (-1) input.actions input.prod input.deps).attach
    return ⟨⟨s,cache,tree,reader,input,preOrder,m,deps,o,
      ParentScope.check_of_resolve p.global.shape s fuel [] source tree ht,
      proof.2,proof.1,rfl,hp,ParentScope.empty_asw _ _ _ _ hp,evaluated,he,ht,rfl⟩,
      ⟨⟨entries.lookup,rfl⟩,⟨aId,bId,ha,hb,
        by change aId ∉ evaluated.actions.map Prod.fst; exact proof.1.symm ▸ fresh.1,
        by change bId ∉ evaluated.actions.map Prod.fst; exact proof.1.symm ▸ fresh.2,
        rfl⟩,hc,nd,⟨seed,hseed,hm⟩,⟨seed,hseed,rfl⟩,hdeps⟩⟩
  else none

@[expose] def build {p loc marker ci source raw budget rows}
    (c : Spine p loc marker ci source raw budget rows) (a : Inputs) (fuel : Nat) :
    Option (Result p fuel source) := (buildChecked c a fuel).map Subtype.val

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.Scoped
