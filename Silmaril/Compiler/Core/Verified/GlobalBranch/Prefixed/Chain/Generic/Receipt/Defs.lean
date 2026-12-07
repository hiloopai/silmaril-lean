module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Defs

/-! Match pinned emission observations against the checked chain. The generator
stage is independent of a sampled model; inactive paths are kept in that stage. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Core Core.Dynamics Preexec PreexecCat WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission TypedSite Binding idMap renameEdges rowMatches typedPath)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- Resolve the inventory path in the actual checked typed declaration; do
not pick a row by its ordinal or by its load/store form. -/
def rootedSiteAt (g : Checked a l tid) (v : Vertex (preexec a l tid)) :
    Option {t : TypedSite // (t.identity.root,t.identity.path) = g.inventory.path v ∧
      t.aid = actionId (preexec a l tid) v} := do
  let rooted := g.inventory.path v
  let root := rooted.1
  let path := rooted.2
  let (key,body) := match root with
    | .initializer => (p.global.name.key,p.global.shape.body)
    | .reader => (p.reader.key,q.source)
  let .mk _ (.action (.mk pol (.mk loc _ op))) ← Skeleton.atPath path body | none
  let origin ← match op with
    | .create .. => some Skeleton.Origin.create
    | .load _ _ .na => some Skeleton.Origin.load
    | .store false _ _ _ .na => some Skeleton.Origin.store
    | _ => none
  let expectedForm : ConcreteRC11.Form := if origin == .load then .load .na else .store .na
  let expectedThread : ConcreteRC11.Thread := if origin == .create then .initial else .ordinary tid
  let event := g.inventory.event v
  let row ← (allActions (preexec a l tid))[v.val]?
  if event.form == expectedForm && event.thread == expectedThread && ((row.polarity == .pos) == (pol == .pos)) then
    some ⟨⟨actionId (preexec a l tid) v, ⟨root,key,path,origin,loc⟩, pol == .pos⟩,rfl,rfl⟩
  else none

def siteAt (g : Checked a l tid) (v : Vertex (preexec a l tid)) : Option TypedSite :=
  (rootedSiteAt g v).map Subtype.val

def sites (g : Checked a l tid) : Option (List TypedSite) :=
  (Cat.vertices (ids (preexec a l tid)).length).mapM (siteAt g)

/-- A bijection with the parsed `mk_preexec` inventory and provenance.
This is not a dump of all intermediate map entries. Both unmasked relation
stages are retained, including edges to inactive alternatives. -/
structure Static (g : Checked a l tid) (u : Upstream) (es : List Emission) where
  bindings : List Binding
  upstreamValid : u.validate = .ok ()
  reader : u.functionKey = p.reader.number
  capturedSites : (bindings.map Prod.fst).Perm es
  checkedSites : sites g = some (bindings.map Prod.snd)
  upstreamDomain : (bindings.map fun b => b.1.aid).Perm (u.rows.map Branch.SkeletonV1.Row.id)
  localDomain : (bindings.map fun b => b.2.aid) = ids (preexec a l tid)
  upstreamUnique : (bindings.map fun b => b.1.aid).Nodup
  localUnique : (bindings.map fun b => b.2.aid).Nodup
  uidUnique : (es.map Emission.uid).Nodup
  pathUnique : (bindings.map typedPath).Nodup
  aligned : ∀ b ∈ bindings, b.1.identity = b.2.identity ∧ rowMatches u b = true
  rawPo : renameEdges bindings u.rawPo = some (source a l tid).order
  rawCtrl : renameEdges bindings u.rawCtrl = some (source a l tid).deps.ctrl
  po : renameEdges bindings u.po = some (preexec a l tid).po
  asw : renameEdges bindings u.asw = some (preexec a l tid).asw
  ctrl : renameEdges bindings u.ctrl = some (preexec a l tid).ctrl

def checkStatic (g : Checked a l tid) (u : Upstream) (es : List Emission) : Option (Static g u es) := do
  let ts ← sites g
  let bs ← ts.mapM fun t => do
    let e ← es.find? (fun e => e.identity == t.identity)
    return (e,t)
  if h : u.validate = .ok () ∧ u.functionKey = p.reader.number ∧ (bs.map Prod.fst).Perm es ∧
      sites g = some (bs.map Prod.snd) ∧ (bs.map fun b => b.1.aid).Perm (u.rows.map Branch.SkeletonV1.Row.id) ∧
      (bs.map fun b => b.2.aid) = ids (preexec a l tid) then
    if h' : (bs.map fun b => b.1.aid).Nodup ∧ (bs.map fun b => b.2.aid).Nodup ∧
        (es.map Emission.uid).Nodup ∧ (bs.map typedPath).Nodup ∧
        (∀ b ∈ bs, b.1.identity = b.2.identity ∧ rowMatches u b = true) then
      if h'' : renameEdges bs u.rawPo = some (source a l tid).order ∧
          renameEdges bs u.rawCtrl = some (source a l tid).deps.ctrl ∧ renameEdges bs u.po = some (preexec a l tid).po ∧
          renameEdges bs u.asw = some (preexec a l tid).asw ∧ renameEdges bs u.ctrl = some (preexec a l tid).ctrl then
        some ⟨bs,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,
          h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2,h''.1,h''.2.1,h''.2.2.1,h''.2.2.2.1,h''.2.2.2.2⟩
      else none
    else none
  else none

inductive Observation where
  | inactive
  | unspecifiedCreate
  | read (value : Int)
  | write (value : Int)
  deriving DecidableEq, Repr

/-- Decode the actual primitive value readout. Unspecified Create is not a
numeric write, and a false guard requires no primitive readout. -/
def observed (e : Skeleton.Projected.Execution) (i : Nat) : Option Observation := do
  let s ← e.source i
  if !(← Skeleton.Projected.truth e s.guardValue) then return .inactive
  let primitive ← e.readout i "primitive"
  let value := primitive.value
  let matchesValue := Skeleton.Projected.matchesAst e value
  if s.tid == e.initialTid then
    if !s.read && matchesValue (Skeleton.ExactRf.ctor Skeleton.ExactRf.vint "unspecified_Int" [Skeleton.ReturnJoin.signedType]) then
      some .unspecifiedCreate else none
  else
    let (_, [arg]) ← e.ast.app value | none
    if matchesValue (Skeleton.ExactRf.ctor Skeleton.ExactRf.vint "specified_Int" [.ref .int arg]) then
      let integer ← Skeleton.Projected.integerValue e arg
      some (if s.read then .read integer else .write integer)
    else none

def expected (g : Checked a l tid) (v : Vertex (preexec a l tid)) : Option Observation :=
  if activeB (preexec a l tid) (valuation a) (actionId (preexec a l tid) v) then
    let event := g.inventory.event v
    if event.thread == .initial then some .unspecifiedCreate
    else if event.form.kind.isRead then (g.values.readResult v).map Observation.read
    else (g.values.storePayload v).map Observation.write
  else some .inactive

variable {g : Checked a l tid} {u : Upstream} {es : List Emission}

/-- The partial inverse is total on each checked carrier when the static
receipt succeeds. IDs are related, not identified across the two generators. -/
def Static.upstreamId (k : Static g u es) (v : Vertex (preexec a l tid)) : Option Nat :=
  ((idMap k.bindings).map Prod.swap).lookup (actionId (preexec a l tid) v)

def Static.observedAt (k : Static g u es) (e : Skeleton.Projected.Execution) (v : Vertex (preexec a l tid)) :
    Option Observation := (k.upstreamId v).bind (observed e)

def observedSpan (e : Skeleton.Projected.Execution) (id : Nat) : Option (Int × Int) := do
  let address := fun tag => (e.readout id tag).bind fun r => Skeleton.Projected.addressValue e r.value
  return (← address "base", ← address "max")

/-- Only the captured evaluator's inclusive event endpoints, not pointer
provenance, allocation bounds, or the Raw slot address. -/
def expectedSpan (v : Vertex (preexec a l tid)) : Option (Int × Int) :=
  if activeB (preexec a l tid) (valuation a) (actionId (preexec a l tid) v) then
    some (l.evaluated.span.base.index,l.evaluated.span.max.index)
  else none

/-- A sampled, independently captured model joined through the existing
Projected checker. The per-vertex check also covers false guard observations. -/
structure Sample (k : Static g u es) (pmap : Skeleton.Projected.Capture) (r : Skeleton.Enumerator.Capture)
    (cat : Skeleton.CatSource.Capture) (deps : Skeleton.Dependencies.Capture) (n : Nat) where
  execution : Skeleton.Projected.Execution
  atIndex : pmap.executions[n]? = some execution
  sourceJoin : Skeleton.Projected.check pmap r cat deps u = true
  vertexAgreement : ∀ v, (expected g v).isSome = true ∧ k.observedAt execution v = expected g v
  inclusiveSpan : ∀ v, (k.upstreamId v).bind (observedSpan execution) = expectedSpan (l := l) v

def checkSample (k : Static g u es) (pmap : Skeleton.Projected.Capture) (r : Skeleton.Enumerator.Capture)
    (cat : Skeleton.CatSource.Capture) (deps : Skeleton.Dependencies.Capture) (n : Nat) :
    Option (Sample k pmap r cat deps n) := do
  if hj : Skeleton.Projected.check pmap r cat deps u = true then
    match he : pmap.executions[n]? with
    | none => none
    | some e =>
      if hv : ∀ v, (expected g v).isSome = true ∧ k.observedAt e v = expected g v then
        if hs : ∀ v, (k.upstreamId v).bind (observedSpan e) = expectedSpan (l := l) v then
          some ⟨e,he,hj,hv,hs⟩
        else none
      else none
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
