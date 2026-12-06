module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport

open Silmaril.Logic.Smt
open GuardBinding (natural)
open GuardBinding.Semantics.Decision (wireName)
open MemoryAssertions (AstSort Assertion Row)

structure Producer where
  role : String
  slot : Nat
  constructed : Nat
  queued : Nat

structure Capture where
  ast : MemoryAssertions.Capture
  bindCount : Nat
  producers : List Producer

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128 * 1024 then none else
    let some [.list [.atom "pointer-support-v1",
      .list [.atom "stage", .atom "generic-cat-after-construction-before-solver-add"],
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "function-key", fn], .list (.atom "queue" :: q), .list [.atom "rows", .list rs],
      .list [.atom "support", bn, .list ps, .list gs],
      .list [.atom "sorts", .list ss], .list [.atom "decls", .list ds],
      .list [.atom "terms", .list ts]]] := readForms input.toUTF8.data.toList | none
    let ast ← MemoryAssertions.decodePayload fn q rs gs ss ds ts
    let entries ← ps.mapM fun
      | .list [.atom role,s,r,v] => do return ⟨role, ← natural s, ← natural r, ← natural v⟩
      | _ => none
    return ⟨ast, ← natural bn, entries⟩

private inductive Pattern where
  | numeral (value : Int)
  | app (op name : String) (sort : AstSort) (symbols : List String) (args : List Pattern)

private def Pattern.sort : Pattern → AstSort
  | .numeral _ => .int
  | .app _ _ s _ _ => s

private def datatype (name : String) : AstSort := .datatype (wireName name)
private def ptr := datatype "Ptr_PNVI"
private def addr := datatype "Addr_PNVI"
private def event := datatype "Event"
private def vint := datatype "Loaded_Int"

private def ua (name : String) (s : AstSort) (args : List Pattern := []) : Pattern :=
  .app "uninterpreted" name s [] args
private def ctor (name : String) (s : AstSort) (args : List Pattern := []) : Pattern :=
  .app "constructor" name s [name] args
private def eq (a b : Pattern) : Pattern := .app "eq" "=" .bool [] [a,b]
private def notP (a : Pattern) : Pattern := .app "not" "not" .bool [] [a]
private def addrOf (p : Pattern) : Pattern :=
  .app "accessor" "get_addr" addr ["get_addr", "ptr_pnvi"] [p]
private def index (a : Pattern) : Pattern :=
  .app "accessor" "get_index_pnvi" .int ["get_index_pnvi", "addr_pnvi"] [a]

private def symbolicBase := ua "base_addr_1!138" addr
private def origin := ctor "ptr_pnvi" ptr [.numeral 1, symbolicBase]
private def globalAlias := ua "?_483!71" ptr
private def decisionName := "_488_545!106"
private def decision := ua decisionName .bool
private def pointer (i : Nat) : Option Pattern :=
  if i == 0 then some origin else
    (["_509_511!72", "_501_518!79", "_502_546!107", "_504_558!119", "_506_570!131"][i-1]?).map
      (ua · ptr)

/-- Full original and simplified arm scopes, including the sibling conjunct.
The latter is checked structurally here, not interpreted as the stored value. -/
private def arm (yes queued : Bool) (p : Pattern) : Pattern :=
  let a := if yes then decision else notP decision
  let neg := if yes then notP decision else decision
  let body := Pattern.app "and" "and" .bool [] [eq p globalAlias,
    eq (ua (if yes then "_503_547!108" else "_505_559!120") vint)
      (ctor "specified_Int" vint [.numeral (if yes then 23 else 31)])]
  if queued then .app "or" "or" .bool [] [neg,body] else .app "implies" "=>" .bool [] [a,body]

private def producer (i : Nat) (queued : Bool) : Option Pattern := do
  let p ← pointer (if i == 0 then 1 else i)
  return match i with
  | 0 => eq globalAlias p
  | 1 => eq p origin
  | 3 => arm true queued p
  | 4 => arm false queued p
  | _ => eq p globalAlias

private def manifest := [("global",80),("1",79),("2",63),("3",37),("4",22),("5",6)]

private def matchTree (c : MemoryAssertions.Capture) : Nat → Nat → Pattern → Bool
  | 0, _, _ => false
  | _+1, i, .numeral v => match c.terms[i]? with
    | some (.int w) => v == w
    | _ => false
  | n+1, i, .app op name r ss ps => ((c.app i).any fun (d,args) =>
      d.op == op && d.name == wireName name && c.sorts[d.range]? == some r &&
      d.domain.map (fun a => c.sorts[a]?) == ps.map (some ∘ Pattern.sort) &&
      d.parameters == ss.map (fun s => .list [.atom "symbol", .atom (wireName s)]) &&
      args.length == ps.length && (args.zip ps).all (fun (arg,p) => matchTree c n arg p))

private def slots (xs : List Assertion) := xs.map fun a => (a.aid,a.genericSlot,a.queueSlot)
private def uniqueNames (c : MemoryAssertions.Capture) : Bool :=
  let names := (c.decls.filter fun d => d.op == "uninterpreted").toList.map (·.name)
  names.length == names.eraseDups.length

private def eventTerm (aid : Nat) : Pattern := ctor ("#E_" ++ toString aid) event

private def pointers (a : MemoryAssertions.Capture) : Bool :=
  [ptr,addr,event,vint].all (fun s => (a.sorts.filter (· == s)).size == 1) &&
    a.rows.all fun r => matchTree a 8 r.event (eventTerm r.aid) &&
      ((pointer r.aid).any fun p => matchTree a 8 r.pointer p)

private def attachment (a m : MemoryAssertions.Capture) : Bool :=
  let rows := fun (c : MemoryAssertions.Capture) => c.rows.map fun r => (r.aid,r.tid,r.read)
  a.functionKey == m.functionKey && a.queuePrefix == m.queuePrefix && a.commonCount == m.commonCount &&
    a.genericCount == m.genericCount && a.queueCount == m.queueCount && rows a == rows m &&
    pointers a && pointers m && uniqueNames a && uniqueNames m

private def equation (label : String) (c : MemoryAssertions.Capture) (a : Assertion) : Bool :=
  (pointer a.aid).any fun p =>
    let base := addrOf p
    let e := eventTerm a.aid
    let lhs := ua (if label == "base" then "addr!159" else "addr_max!158") addr [e]
    let max := ctor "addr_pnvi" addr [.app "add" "+" .int [] [index base, .numeral 3]]
    matchTree c 10 a.term (eq lhs (if label == "base" then base else max))

private def groups (a m : MemoryAssertions.Capture) : Bool :=
  a.groups.map Prod.fst == ["base","max"] && a.groups.all fun (label,xs) =>
    (m.groups.lookup label).any fun ys => slots xs == slots ys &&
      xs.all (equation label a) && ys.all (equation label m)

/-- Structural certificate for the complete pointer-alias slice and the
unconditional inclusive event-span equations. No valuation is certified. -/
def checked (g : GuardBinding.Capture) (m : MemoryAssertions.Capture)
    (loc : SameLocation.Capture) (c : Capture) : Bool :=
  c.bindCount == 81 && g.decision.slot == 42 &&
    g.positive == .list [.atom "const", .atom (wireName decisionName), .atom "bool"] &&
    g.negative == .list [.atom "not", g.positive] &&
    MemoryAssertions.tablesOk c.ast && attachment c.ast m && attachment c.ast loc.ast &&
    groups c.ast m && c.producers.map (fun p => (p.role,p.slot)) == manifest &&
    c.producers.zipIdx.all fun (p,i) =>
      (producer i false).any (matchTree c.ast 10 p.constructed) &&
      (producer i true).any (matchTree c.ast 10 p.queued)

structure Linked (g : GuardBinding.Capture) (m : MemoryAssertions.Capture)
    (loc : SameLocation.Capture) (c : Capture) : Type where
  valid : checked g m loc c = true

variable {t : TypedBranch.Capture} {o : Observations} {n : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o n u es} {g : GuardBinding.Capture} {m : MemoryAssertions.Capture}
  {loc : SameLocation.Capture}

def link (_ : GuardBinding.Linked k g) (_ : SameLocation.Linked m loc) (c : Capture) :
    Option (Linked g m loc c) :=
  if h : checked g m loc c then some ⟨h⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport
