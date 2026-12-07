module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds

open Silmaril.Logic.Smt (SE)
open Installed
open GuardBinding.Semantics (Valuation)

def ptr : SE := .atom "x5074725f504e5649"
def addr : SE := .atom "x416464725f504e5649"
def dt (k : SE) : SE := .list [.atom "dt",k]
def accessor (k : SE) (field : String) : SE :=
  .list [.atom "access",k,.atom "0",.atom field]
def app (s k : SE) (xs : List SE) : SE := .list [s,k,.list xs]

def ptrSchema : SE := .list [ptr,
  .list [.atom "x7074725f706e7669", .list [.atom "x6765745f70726f76", intSort],
    .list [.atom "x6765745f61646472", dt addr]],
  .list [.atom "x6e756c6c5f706e7669"], .list [.atom "x666e5f706e7669"]]
def addrSchema : SE := .list [addr,
  .list [.atom "x616464725f706e7669", .list [.atom "x6765745f696e6465785f706e7669", intSort]]]

inductive Side where
  | lower | upper
  deriving DecidableEq, Repr

def uf : Side → SE
  | .lower => .list [.atom "uf", .atom "x5f5f616c6c6f635f6d696e2131", .list [intSort], intSort]
  | .upper => .list [.atom "uf", .atom "x5f5f616c6c6f635f6d61782132", .list [intSort], intSort]

def cmpKey (s : Side) : SE :=
  .list [.atom "op", .atom (if s = .lower then "ge" else "le"), .list [intSort,intSort], boolSort]

def ordered {α : Type} (s : Side) (index bound : α) : List α :=
  if s = .lower then [index,bound] else [bound,index]

def indexTerm (p : SE) : SE :=
  app intSort (accessor addr "0") [app (dt addr) (accessor ptr "1") [p]]
def provTerm (p : SE) : SE := app intSort (accessor ptr "0") [p]

def term (s : Side) (name : String) : SE :=
  let p := scalar (dt ptr) name
  app boolSort (cmpKey s) (ordered s (indexTerm p) (app intSort (uf s) [provTerm p]))

/-- The checked `Addr_PNVI` schema has one constructor with one integer
field; use its index directly, as in the typed pointer support evaluator.
The off-constructor functions are shared with any other PNVI slices, and the
allocation symbols are two distinct total unary integer functions. -/
structure PNVI where
  pointer : String → Body1.Pointer Int
  offProvenance : Body1.Pointer Int → Int
  offAddress : Body1.Pointer Int → Int
  allocMin : Int → Int
  allocMax : Int → Int

def predicate (v : PNVI) (s : Side) (name : String) : Prop :=
  let p := v.pointer (smtName name)
  let index := p.address v.offAddress
  let prov := p.provenance v.offProvenance
  match s with
  | .lower => v.allocMin prov ≤ index
  | .upper => v.allocMax prov ≤ index

def pointerName (t : SE) : Option String := do
  let .list [_,_,.list [.list [_,_,.list [p]]]] := t | none
  scalarName (dt ptr) p

/-- Invert exactly the supported syntax. Failure leaves the original atom
interpretation alone; this does not reflect arbitrary arithmetic. -/
def quote (t : SE) : Option (Side × String) := do
  let .list [_,_,.list [a,b]] := t | none
  let name ← (pointerName a).orElse (fun _ => pointerName b)
  if term .lower name == t then return (.lower,name)
  else if term .upper name == t then return (.upper,name)
  else none

def project (v : PNVI) (m : Replay.Model) : Replay.Model :=
  { m with atom := fun t => (quote t).elim (m.atom t) fun (s,n) => predicate v s n }

def realize (v : Valuation) (pnvi : PNVI) (m : Replay.Model) : Replay.Model :=
  Reflected.realizeBool v (project pnvi m)

def unary (p : LinkedPacket) (i : Nat) (s k : SE) : Option Nat := do
  let n ← p.nodes[i]?
  guard (n.ty == s && n.key == k)
  let [j] := n.kids | none
  return j

/-- Ordered packet-local handles for one comparison. Both chains must reach
one and the same constant reference, not merely equal projected values. -/
structure Refs where
  comparison : Nat
  index : Nat
  address : Nat
  bound : Nat
  provenance : Nat
  pointer : Nat
  deriving Repr

def wiring (p : LinkedPacket) (s : Side) (i : Nat) : Option (Refs × String) := do
  let c ← p.nodes[i]?
  guard (c.ty == boolSort && c.key == cmpKey s)
  let [a,b] := c.kids | none
  let (index,bound) := if s = .lower then (a,b) else (b,a)
  let address ← unary p index intSort (accessor addr "0")
  let pointer ← unary p address (dt addr) (accessor ptr "1")
  let provenance ← unary p bound intSort (uf s)
  let provPointer ← unary p provenance intSort (accessor ptr "0")
  guard (pointer == provPointer)
  let n ← p.nodes[pointer]?
  guard (n.ty == dt ptr && n.kids.isEmpty)
  return (⟨i,index,address,bound,provenance,pointer⟩, ← scalarName (dt ptr) n.expanded)

structure Linked (p : LinkedPacket) (s : Side) (i : Nat) where
  refs : Refs
  name : String
  wired : wiring p s i = some (refs,name)
  meaning : Replay.meaning p.nodes i = some (term s name)
  quoted : quote (term s name) = some (s,name)

def link (p : LinkedPacket) (s : Side) (i : Nat) : Option (Linked p s i) := do
  guard (p.packet.datatypes.contains ptrSchema && p.packet.datatypes.contains addrSchema)
  match h : wiring p s i with
  | none => none
  | some (refs,name) =>
      if q : Replay.meaning p.nodes i = some (term s name) ∧
          quote (term s name) = some (s,name) then
        some ⟨refs,name,h,q.1,q.2⟩
      else none

def ancestors (p : LinkedPacket) (root : Nat) : Array Bool := Id.run do
  let mut found := (Array.replicate p.nodes.size false).setIfInBounds root true
  for j in [:p.nodes.size] do
    let i := p.nodes.size - 1 - j
    if found[i]! then
      if let some n := p.nodes[i]? then
        for k in n.kids do found := found.setIfInBounds k true
  return found

structure Pair (p : LinkedPacket) (lower upper : Nat) where
  lo : Linked p .lower lower
  hi : Linked p .upper upper
  sharedIndex : lo.refs.index = hi.refs.index
  sharedProvenance : lo.refs.provenance = hi.refs.provenance
  sharedPointer : lo.refs.pointer = hi.refs.pointer

/-- Check only the observed allocation pair inside the actual post-pop
implication. Selecting the pair does not assert the implication or a model. -/
def checkPair (p : LinkedPacket) (lower upper : Nat) : Option (Pair p lower upper) := do
  let i ← p.roots[1315]?
  let n ← p.nodes[i]?
  let [tracker,payload] := n.kids | none
  guard (tracker == p.tracker && n.key == impliesKey)
  let found := ancestors p payload
  guard (found[lower]?.getD false && found[upper]?.getD false)
  let lo ← link p .lower lower
  let hi ← link p .upper upper
  if h : lo.refs.index = hi.refs.index ∧ lo.refs.provenance = hi.refs.provenance ∧
      lo.refs.pointer = hi.refs.pointer then
    return ⟨lo,hi,h.1,h.2.1,h.2.2⟩
  else none

def wrapper (tracker : String) (items : List SE) : SE :=
  app boolSort impliesKey [scalar boolSort tracker, Replay.Scoped.notTerm (Replay.andTerm items)]

structure Slot (p : LinkedPacket) where
  tracker : Reflected.NamedTracker p
  root : Nat
  items : List SE
  priorRows : List Row
  ordered : p.roots[1315]? = some root
  exact : Replay.meaning p.nodes root = some (wrapper tracker.name items)
  trackerTerm : p.packet.tracker = scalar boolSort tracker.name
  queue : p.packet.assertions = priorRows ++ [.fixed (wrapper tracker.name items)]

def checkSlot (p : LinkedPacket) : Option (Slot p) := do
  let tracker ← Reflected.namedTracker p
  let root ← p.roots[1315]?
  let t ← Replay.meaning p.nodes root
  let .list [_,_,.list [_,.list [_,_,.list [.list [_,_,.list xs]]]]] := t | none
  let code := wrapper tracker.name xs
  if h : p.roots[1315]? = some root ∧ Replay.meaning p.nodes root = some code ∧
      p.packet.tracker = scalar boolSort tracker.name then
    match hp : p.packet.assertions.reverse with
    | .fixed last :: prev =>
        if he : last = code ∧ prev.length = 1315 then
          let rowEq := congrArg List.reverse hp
          some ⟨tracker,root,xs,prev.reverse,h.1,h.2.1,h.2.2,by simpa [he.1] using rowEq⟩
        else none
    | _ => none
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds
