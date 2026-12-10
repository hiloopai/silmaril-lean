module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection

open CoreAdapter Preexec
open Skeleton (Emission Identity)
open TypedProfile (Wire fields)
open Silmaril.TaggedCodec.Codec (nat int)
open Silmaril.Formats.SExpEncoding (printTagged)

/-- The pointer, payload and predicate are AST references, not values. -/
structure Row where
  aid : Nat
  tid : Int
  positive : Bool
  load : Bool
  predicate : Nat
  ptr : Nat
  payload : Nat
  ty : String
  deriving DecidableEq

def Row.role (r : Row) : ActionMap.Row := ⟨r.aid,r.tid⟩

def decodeRow (w : Wire) : Option Row := do
  let .tag k _ _ := w | none
  guard (k == "load" || k == "store")
  let [i,t,p,g,x,v,ty,mo] ← fields k w | none
  let positive ← match p with
    | .tag "pos" 0 _ => some true
    | .tag "neg" 0 _ => some false
    | _ => none
  let [] ← fields "NA" mo | none
  return ⟨← nat.dec i,← int.dec t,positive,k == "load",← nat.dec g,
    ← nat.dec x,← nat.dec v,printTagged ty⟩

abbrev Bindings := List (Nat × Row)

/-- Only pre-stage fields. No parents are admitted in this profile. -/
structure Cut where
  supplied : List Row
  raw : Edges
  deps : ActionMap.Deps
  updates : Bindings
  snapshot : Bindings

def edges (w : Wire) : Option Edges := do
  (← fields "$list" w).mapM fun x => do
    let [i,j] ← fields "$tuple" x | none
    return (← nat.dec i,← nat.dec j)

def binding : List Wire → Option (Nat × Row)
  | [i,w] => do return (← nat.dec i,← decodeRow w)
  | _ => none

/-- Retain the original order of repeated updates and both ID columns.
The final snapshot's enumeration order has no semantic significance. -/
def decodeCut (xs : List Wire) : Option Cut := do
  let [[rs,raw,addr,data,ctrl,map,parents]] := xs.filterMap (fields "before_mk_preexec") | none
  let [_] := xs.filterMap (fields "SSA") | none
  let _ ← fields "before_mk_preexec" (← xs.getLast?)
  let early := xs.takeWhile fun w => (fields "SSA" w).isNone
  guard (early.all fun w => ["map","emit","visit"].all fun k => (fields k w).isNone)
  let [] ← fields "$list" parents | none
  let updates ← (xs.filterMap (fields "map")).mapM binding
  let snapshot ← (← fields "$list" map).mapM fun x => do binding (← fields "$tuple" x)
  return ⟨← (← fields "$list" rs).mapM decodeRow,← edges raw,
    ⟨← edges addr,← edges data,← edges ctrl⟩,updates,snapshot⟩

/-- Check first installation against the emitted (unmasked) leaf, later
positive replacements and the full last-written snapshot, including ASTs. -/
def Cut.installed (x : Cut) (leaves : List Row) : Bool := Id.run do
  if (x.updates.map Prod.fst).eraseDups != leaves.map Row.aid then return false
  if leaves.length != x.supplied.length then return false
  for (l,r) in leaves.zip x.supplied do
    if {l with predicate := r.predicate} != r then return false
  let mut seen : Bindings := []
  for (i,a) in x.updates do
    let some orig := leaves.find? (·.aid == i) | return false
    if a != (if (seen.lookup i).isSome then {orig with positive := true} else orig) then return false
    seen := (i,a) :: seen
  return x.snapshot.all fun (i,a) => seen.lookup i == some a && a.positive

/-- Rightmost update for each key, retaining the row's own aid and tid. -/
def Cut.final (x : Cut) : ActionMap.Table :=
  fun i => (x.updates.reverse.lookup i).map Row.role

/-- Ordered ID/thread fragment of bmc_incremental.ml:5418–5460 at
b3e11ea334e95359907d4abf9194f0e7fedc6c6a. The initial tid is −1. -/
def Cut.run (x : Cut) :=
  ActionMap.project x.final (fun _ => none) (-1) (x.supplied.map Row.role) x.raw x.deps

/-- Native names only. The two global IDs are separate from the local
reader's path codes. The control pair is in no-then-yes order. -/
structure Layout where
  create : Nat
  init : Nat
  reader : ReaderLog
  guardAid : Nat
  yes : Nat
  no : Nat

def Layout.ids (s : Layout) := s.create :: s.init :: s.reader.supplied
def Layout.ctrl (s : Layout) : Edges := [(s.guardAid,s.no),(s.guardAid,s.yes)]
def Layout.thread (s : Layout) (i : Nat) : Int := if i = s.create then -1 else 0

def Layout.prediction (s : Layout) : ActionMap.Projected :=
  ⟨⟨s.init,0⟩ :: s.reader.supplied.map (⟨·,0⟩), [⟨s.create,-1⟩],
    cartesian [s.init] s.reader.supplied ++ s.reader.po, [], ⟨[],[],s.ctrl⟩⟩

/-- All checks refer to input lists. In particular, adjacency in the raw
order is not used to choose a writer. -/
structure Assembly (s : Layout) (x : Cut) : Prop where
  distinct : s.ids.Nodup
  supply : x.supplied.map Row.role =
    ⟨s.create,-1⟩ :: ⟨s.init,0⟩ :: s.reader.supplied.map (⟨·,0⟩)
  raw : x.raw = cartesian [s.create,s.init] s.reader.supplied ++ [(s.create,s.init)] ++ s.reader.po
  deps : x.deps = ⟨[],[],s.ctrl⟩
  ends : ∀ e ∈ s.reader.po, e.1 ∈ s.reader.supplied ∧ e.2 ∈ s.reader.supplied
  control : ∀ e ∈ s.ctrl, e ∈ s.reader.po
  writes : ∀ w ∈ x.updates, w.1 ∈ s.ids ∧ w.2.role = ⟨w.1,s.thread w.1⟩
  total : ∀ i ∈ s.ids, i ∈ x.updates.map Prod.fst
  domain : (x.snapshot.map Prod.fst).Perm s.ids
  last : ∀ i ∈ s.ids, x.snapshot.lookup i = x.updates.reverse.lookup i

def assemble (s : Layout) (x : Cut) : Option (PLift (Assembly s x)) := do
  if h : s.ids.Nodup ∧ x.supplied.map Row.role =
      ⟨s.create,-1⟩ :: ⟨s.init,0⟩ :: s.reader.supplied.map (⟨·,0⟩) ∧
      x.raw = cartesian [s.create,s.init] s.reader.supplied ++ [(s.create,s.init)] ++ s.reader.po ∧
      x.deps = ⟨[],[],s.ctrl⟩ ∧
      (∀ e ∈ s.reader.po, e.1 ∈ s.reader.supplied ∧ e.2 ∈ s.reader.supplied) ∧
      (∀ e ∈ s.ctrl, e ∈ s.reader.po) then
    if k : (∀ w ∈ x.updates, w.1 ∈ s.ids ∧ w.2.role = ⟨w.1,s.thread w.1⟩) ∧
        (∀ i ∈ s.ids, i ∈ x.updates.map Prod.fst) ∧ (x.snapshot.map Prod.fst).Perm s.ids ∧
        (∀ i ∈ s.ids, x.snapshot.lookup i = x.updates.reverse.lookup i) then
      return ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,
        k.1,k.2.1,k.2.2.1,k.2.2.2⟩⟩
    else none
  else none

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel)

/-- Recover names from the provenance sidecar, never by sorting. The
discarded prefix of raw edges is checked in full by `assemble`. -/
def layout (x : Cut) (es : List Emission) (ws : List WriteRow) : Option Layout := do
  let c :: i :: rs := es | none
  let names := rs.map fun e => (e.identity.path,e.aid)
  let body := (x.supplied.drop 2).map Row.aid
  let start := (cartesian [c.aid,i.aid] body).length + 1
  let r : ReaderLog := ⟨ws,names,body,x.raw.drop start⟩
  let lookup := fun path => names.lookup (q.body.spine.readerPath ++ path)
  return ⟨c.aid,i.aid,r,← lookup q.body.spine.reader.guardPath,
    ← lookup q.body.spine.reader.yesPath,← lookup q.body.spine.reader.noPath⟩

/-- Resolve owner, location, form and sign in the actual typed syntax.
No evaluated pointer or ranked action ID is used. -/
def sites : Option (List (Identity × Bool)) := do
  let paths : List (Branch.PathRoot × Path) :=
    (.initializer,Stage.create.path) :: (.initializer,Stage.store.path) ::
      q.body.rows.map fun r => (.reader,r.1)
  paths.mapM fun (root,path) => do
    let (key,body) := match root with
      | .initializer => (p.global.name.key,p.global.shape.body)
      | .reader => (p.reader.key,q.source)
    let .mk _ (.action (.mk pol (.mk loc _ op))) ← Skeleton.atPath path body | none
    let origin ← match root,op with
      | .initializer,.create .. => some Skeleton.Origin.create
      | .reader,.load _ _ .na => some Skeleton.Origin.load
      | _,.store false _ _ _ .na => some Skeleton.Origin.store
      | _,_ => none
    return (⟨root,key,path,origin,loc⟩,pol == .pos)

def observedSites (es : List Emission) (x : Cut) :=
  (es.zip x.supplied).map fun (e,r) => (e.identity,r.positive)

variable (a : EndOf q n) (b : Bool) (x : Cut) (es : List Emission) (ws : List WriteRow)

variable (leaves : List Row)

/-- A comparison of the supplied rows, writes and typed registration.
The executable checks the input leaves and cache against the SSA observer.
No post-stage capture is available to this checker. -/
structure Certificate where
  history : x.installed leaves = true
  names : Layout
  source : layout q x es ws = some names
  input : Assembly names x
  replay : Match q a b names.reader
  actions : es.map Emission.aid = names.ids
  uids : (es.map Emission.uid).Nodup
  paths : (es.map fun e => (e.identity.root,e.identity.path)).Nodup
  typed : sites q = some (observedSites es x)
  forms : es.map (fun e => e.identity.origin) = x.supplied.map fun r =>
    if r.load then Skeleton.Origin.load else if r.tid = -1 then .create else .store
  visits : ∀ e ∈ es.drop 2, ∃ w ∈ ws, w.path = e.identity.path ∧ w.uid = e.uid

def check : Option (Certificate q a b x es ws leaves) := do
  if hist : x.installed leaves = true then
    let ⟨s,hs⟩ ← (layout q x es ws).attach
    let ⟨input⟩ ← assemble s x
    let ⟨replay⟩ ← Observed.check q a b s.reader
    if h : es.map Emission.aid = s.ids ∧ (es.map Emission.uid).Nodup ∧
        (es.map fun e => (e.identity.root,e.identity.path)).Nodup ∧
        sites q = some (observedSites es x) ∧
        es.map (fun e => e.identity.origin) = (x.supplied.map fun r =>
          if r.load then Skeleton.Origin.load else if r.tid = -1 then .create else .store) ∧
        (∀ e ∈ es.drop 2, ∃ w ∈ ws, w.path = e.identity.path ∧ w.uid = e.uid) then
      return ⟨hist,s,hs,input,replay,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
    else none
  else none

/-- Partial renaming on the reader footprint only. Neither global has a
reader leaf code. -/
def rename (r : ReaderLog) (edges : Edges) : Option Edges :=
  edges.mapM fun (i,j) => do return (← r.links.lookup i, ← r.links.lookup j)

open Replay in
/-- Drop exactly the explicit initializer and its retained Cartesian
edges before renaming. Both arms keep their static positions. -/
def Aligned (s : Layout) (o : ActionMap.Projected) : Prop :=
  let r := s.reader
  let skip := (cartesian [s.init] r.supplied).length
  o = s.prediction ∧ r.links.map Prod.fst = (o.ordinary.drop 1).map ActionMap.Row.id ∧
  (r.links.map Prod.snd).Nodup ∧
  rename r o.deps.ctrl = some [(guardId q,noId q),(guardId q,yesId q)] ∧
  ∃ out, produce q a b = some out ∧ rename r (o.po.drop skip) = some out.po ∧
    r.links.map Prod.snd = out.ids ∧ out.actions = (front q).map (·,true) ++
      [(guardId q,true),(yesId q,b),(noId q,!b),(resultId q,true)]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection
