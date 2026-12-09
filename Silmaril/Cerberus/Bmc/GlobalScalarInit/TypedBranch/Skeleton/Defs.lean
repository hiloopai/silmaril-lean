module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.SkeletonV1.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton

open Core CoreAdapter TypedProfile
open Branch (PathRoot)
open Silmaril.TaggedCodec.Codec (nat str list)
abbrev Upstream := Branch.SkeletonV1.Capture

inductive Origin where
  | create | store | load
  deriving DecidableEq, Repr

/-- Identity of a leaf in a selected declaration, not an emission number.
Create and the explicit initializer store can have the same source location. -/
structure Identity where
  root : PathRoot
  key : Digest × Nat
  path : Path
  origin : Origin
  loc : Loc
  deriving DecidableEq

structure Emission where
  aid : Nat
  uid : Nat
  identity : Identity
  deriving DecidableEq

def emission (w : Wire) : Option Emission := do
  let [aid, uid, root, owner, path, kind, loc] ← fields "site" w | none
  let root ←
    if let some [] := fields "global" root then some PathRoot.initializer
    else if let some [] := fields "reader" root then some PathRoot.reader else none
  let origin ←
    if let some [] := fields "from-create" kind then some Origin.create
    else if let some [] := fields "store" kind then some Origin.store
    else if let some [] := fields "load" kind then some Origin.load else none
  if !supportedSymbol owner then none else
    let sym ← Codec.sym.dec owner
    return ⟨← nat.dec aid, ← nat.dec uid,
      ⟨root, sym.key, ← (list nat).dec path, origin, ← wireLocation loc⟩⟩

/-- The rich original locations remain in the sidecar bytes. Its decoder uses
the same checked location projection as the paired typed capture. -/
def decode (input : String) : Option (List Emission) := do
  if input.utf8ByteSize > 128 * 1024 then none else pure ()
  let w ← Silmaril.Formats.SExpEncoding.parseTagged? input
  if Silmaril.Formats.SExpEncoding.printTagged w ++ "\n" != input then none else pure ()
  let [version, pin, sites] ← fields "$bmc_skeleton_provenance" w | none
  if (← nat.dec version) != 1 || (← str.dec pin) != TypedProfile.commit then none else
    (← fields "$list" sites).mapM emission

/-- Follow effect children of the actual checked typed body. This is independent
of upstream action enumeration, including the order of the two arm rows. -/
def atPath : Path → Body → Option Body
  | [], e => some e
  | i :: is, .mk _ e => do
    let next ← match e with
      | .bound b | .save _ _ b => if i == 0 then some b else none
      | .if_ _ l r | .sseq _ l r | .wseq _ l r => [l, r][i]?
      | .case_ _ bs => (bs[i]?).map Prod.snd
      | .nd es | .unseq es => es[i]?
      | _ => none
    atPath is next

structure TypedSite where
  aid : Nat
  identity : Identity
  positive : Bool
  deriving DecidableEq

/-- Resolve each Shape path in the checked selected reader or the selected
initializer spine. Inspect the actual action rather than assigning its form
from the position in the carrier. -/
def expected (c : Capture) (s : Branch.Shape) : Option (List TypedSite) :=
  s.occurrences.mapM fun (root, site) => do
    let (key, body) := match root with
      | .initializer => (c.projection.global.name.key, c.projection.global.shape.body)
      | .reader => (c.projection.reader.key, c.reader.source)
    let .mk _ (.action (.mk pol (.mk loc _ op))) ← atPath site.path body | none
    let origin ← match op with
      | .create .. => some Origin.create
      | .load _ _ .na => some Origin.load
      | .store false _ _ _ .na => some Origin.store
      | _ => none
    return ⟨site.id, ⟨root, key, site.path, origin, loc⟩, pol == .pos⟩

abbrev Binding := Emission × TypedSite

def idMap (bs : List Binding) : List (Nat × Nat) := bs.map fun (e,t) => (e.aid,t.aid)

def typedPath (b : Binding) : PathRoot × Path := (b.2.identity.root, b.2.identity.path)

def renameEdges (bs : List Binding) (es : Preexec.Edges) : Option Preexec.Edges :=
  let r := idMap bs
  es.mapM fun (a,b) => do return (← r.lookup a, ← r.lookup b)

def rowMatches (u : Upstream) (b : Binding) : Bool :=
  let (src, typed) := b
  match u.rows.find? (fun row => row.id == src.aid) with
  | none => false
  | some row =>
    let kind := match typed.identity.origin with
      | .load => Branch.SkeletonV1.Kind.load
      | .create | .store => Branch.SkeletonV1.Kind.store
    row.kind == kind && row.positive == typed.positive &&
      (row.thread == u.initialThread) == (typed.identity.origin == .create)

/-- Positive checks made on the exact input objects. `List.Perm` on the domains
admits reordered/renumbered emissions. Edge lists are checked in their original
order, and the raw candidates are not substituted for projected relations. -/
structure Checks (c : Capture) (s : Branch.Shape) (u : Upstream) (es : List Emission)
    (bs : List Binding) : Prop where
  upstreamValid : u.validate = .ok ()
  functionKey : u.functionKey = c.projection.reader.number
  upstreamSites : (bs.map Prod.fst).Perm es
  typedSites : expected c s = some (bs.map Prod.snd)
  typedPaths : bs.map typedPath = s.occurrences.map (fun (root, site) => (root, site.path))
  upstreamDomain : (bs.map fun b => b.1.aid).Perm (u.rows.map Branch.SkeletonV1.Row.id)
  typedDomain : (bs.map fun b => b.2.aid) = Branch.carrier s.global s.body
  upstreamIds : (bs.map fun b => b.1.aid).Nodup
  typedIds : (bs.map fun b => b.2.aid).Nodup
  uniqueUids : (es.map Emission.uid).Nodup
  uniquePaths : (bs.map typedPath).Nodup
  sameSites : ∀ b ∈ bs, b.1.identity = b.2.identity ∧ rowMatches u b = true
  po : renameEdges bs u.po = some s.preexec.po
  asw : renameEdges bs u.asw = some s.preexec.asw
  ctrl : renameEdges bs u.ctrl = some s.preexec.ctrl
  rawPo : renameEdges bs u.rawPo = some (s.source 0).order
  rawCtrl : renameEdges bs u.rawCtrl = some (s.source 0).deps.ctrl

/-- A successful run constructs a proof of preparation, rooted action-path
bijection and both relation-stage correspondences. No assertion about guard
values, allocation identity or model extraction is part of the certificate. -/
structure Certificate (c : Capture) (o : Observations) (first : Nat)
    (u : Upstream) (es : List Emission) where
  shape : Branch.Shape
  prepared : c.prepare o first = some shape
  bindings : List Binding
  proved : Checks c shape u es bindings

def checkPrepared (c : Capture) (o : Observations) (first : Nat) (u : Upstream) (es : List Emission)
    (s : Branch.Shape) (hs : c.prepare o first = some s) : Option (Certificate c o first u es) := do
  let some ts := expected c s | none
  let bs ← ts.mapM fun t => do
    let e ← es.find? (fun e => e.identity == t.identity)
    return (e,t)
  if h₀ : u.validate = .ok () ∧ u.functionKey = c.projection.reader.number ∧
      (bs.map Prod.fst).Perm es ∧ expected c s = some (bs.map Prod.snd) ∧
      bs.map typedPath = s.occurrences.map (fun (root, site) => (root, site.path)) ∧
      (bs.map fun b => b.1.aid).Perm (u.rows.map Branch.SkeletonV1.Row.id) ∧
      (bs.map fun b => b.2.aid) = Branch.carrier s.global s.body then
    if h₁ : (bs.map fun b => b.1.aid).Nodup ∧ (bs.map fun b => b.2.aid).Nodup ∧
        (es.map Emission.uid).Nodup ∧ (bs.map typedPath).Nodup ∧
        (∀ b ∈ bs, b.1.identity = b.2.identity ∧ rowMatches u b = true) then
      if h₂ : renameEdges bs u.po = some s.preexec.po ∧ renameEdges bs u.asw = some s.preexec.asw ∧
          renameEdges bs u.ctrl = some s.preexec.ctrl ∧ renameEdges bs u.rawPo = some (s.source 0).order ∧
          renameEdges bs u.rawCtrl = some (s.source 0).deps.ctrl then
        some ⟨s, hs, bs,
          ⟨h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2.1, h₀.2.2.2.2.1, h₀.2.2.2.2.2.1, h₀.2.2.2.2.2.2,
            h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2,
            h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2⟩⟩
      else none
    else none
  else none

def check (c : Capture) (o : Observations) (first : Nat) (u : Upstream) (es : List Emission) :
    Option (Certificate c o first u es) :=
  match h : c.prepare o first with
  | none => none
  | some s => checkPrepared c o first u es s h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton
