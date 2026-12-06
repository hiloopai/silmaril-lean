module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Defs

/-! Exact installed Common read-from obligations for the pinned six-event carrier. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf

open Silmaril.Logic.Smt GuardBinding
open GuardBinding.Semantics.Decision (wireName minName maxName)
open MemoryAssertions (AstSort Row)
open PointerSupport (datatype)

structure Capture where
  ast : MemoryAssertions.Capture
  eventSort : Nat
  inverse : Nat
  constructors : List Nat

/-- The inventory is obtained from `Datatype.get_constructors` on the actual
`rf_inv` sort, not from occurrences in the queue or in the row map. -/
def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128*1024 then none else
    let some [.list [.atom "exact-rf-v1",
      .list [.atom "stage", .atom "generic-cat-after-construction-before-solver-add"],
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "function-key", fn], .list (.atom "queue" :: q), .list [.atom "rows", .list rs],
      .list [.atom "groups", .list gs], .list [.atom "inventory", si, di, .list ci],
      .list [.atom "sorts", .list ss], .list [.atom "decls", .list ds], .list [.atom "terms", .list ts]]] :=
      readForms input.toUTF8.data.toList | none
    return ⟨← MemoryAssertions.decodePayload fn q rs gs ss ds ts, ← natural si, ← natural di,
      ← ci.mapM natural⟩

def sym (s : String) := SE.list [.atom "symbol", .atom (wireName s)]

def inventory (c : Capture) : Bool :=
  let a := c.ast
  a.sorts[c.eventSort]? == some PointerSupport.event &&
  ((a.decls[c.inverse]?).any fun d => d.op == "uninterpreted" && d.name == wireName "rf_inv!155" &&
    d.parameters.isEmpty && d.domain == [c.eventSort] && d.range == c.eventSort) &&
  (a.rows.map Row.aid).isPerm [0,1,2,3,4,5] && c.constructors.length == 6 &&
  c.constructors.length == c.constructors.eraseDups.length &&
  a.rows.all fun r => (do
    let .app i [] ← a.terms[r.event]? | none
    let d ← a.decls[i]?
    let name := PointerSupport.eventName r.aid
    return c.constructors.contains i && d.op == "constructor" && d.domain.isEmpty &&
      d.range == c.eventSort && d.name == wireName name && d.parameters == [sym name]) == some true

/-- An exact ordered AST tree with identity-bearing leaves. -/
inductive Tree where
  | ref (sort : AstSort) (id : Nat)
  | app (sort : AstSort) (op name : String) (parameters : List SE) (children : List Tree)

def Tree.sort : Tree → AstSort
  | .ref s _ | .app s .. => s

def app (s : AstSort) (op name : String) (xs : List Tree) : Tree := .app s op name [] xs
def ua (s : AstSort) (name : String) (xs : List Tree := []) := app s "uninterpreted" name xs
def ctor (s : AstSort) (name : String) (xs : List Tree := []) : Tree := .app s "constructor" name [sym name] xs
def acc (s : AstSort) (name tag : String) (x : Tree) : Tree := .app s "accessor" name [sym name,sym tag] [x]
def b := app .bool
def andT := b "and" "and"
def orT := b "or" "or"
def eq (x y : Tree) := b "eq" "=" [x,y]
def ite (s : AstSort) (x y z : Tree) := app s "ite" "if" [x,y,z]

def matchesTree (a : MemoryAssertions.Capture) : Nat → Nat → Tree → Bool
  | 0, _, _ => false
  | _+1, i, .ref s j => i == j && ((a.app i).any fun (d,_) => a.sorts[d.range]? == some s)
  | n+1, i, .app s op name ps xs => (a.app i).any fun (d,ys) =>
    d.op == op && d.name == wireName name && d.parameters == ps && a.sorts[d.range]? == some s &&
    d.domain.map (fun id => a.sorts[id]?) ==
      (if op == "and" || op == "or" then [some .bool, some .bool] else xs.map (some ∘ Tree.sort)) &&
    ys.length == xs.length && (ys.zip xs).all fun (j,x) => matchesTree a n j x

def sortId (a : MemoryAssertions.Capture) (s : AstSort) : Option Nat :=
  (List.range a.sorts.size).find? fun i => a.sorts[i]? == some s

def tag (a : MemoryAssertions.Capture) (s : AstSort) (name : String)
    (domain : List AstSort) (x : Tree) : Option Tree := do
  let ids := (List.range a.decls.size).filter fun i => (a.decls[i]?).any fun d =>
    d.op == "constructor" && d.name == wireName name && d.parameters == [sym name] &&
    a.sorts[d.range]? == some s && d.domain.map (fun j => a.sorts[j]?) == domain.map some
  let [id] := ids | none
  return .app .bool "is" "is" [.list [.atom "decl", .atom (toString id)]] [x]

def eventType := datatype "EventType"
def event := PointerSupport.event
def loaded := datatype "Loaded_ty"
def base := datatype "_base_Loaded_ty"
def ptr := PointerSupport.ptr
def addr := PointerSupport.addr
def vint := PointerSupport.vint
def vptr := datatype "Loaded_Ptr_PNVI"
def ctype := datatype "Ctype"
def arrayName := "(Array Int _base_Loaded_ty)"
def varray := datatype ("Loaded_" ++ arrayName)
def guard (e : Tree) := ua .bool "guard!162" [e]
def etype (e : Tree) := ua eventType "etype!161" [e]
def rval (e : Tree) := ua loaded "rval!157" [e]
def asBase (x : Tree) := acc base "_loaded_ty_base" "loaded_ty_base" x
def asInt (x : Tree) := acc vint "_base_loaded_int" "base_loaded_int" (asBase x)
def asArray := acc varray "_loaded_ty_array" "loaded_ty_array"

def isBase (a : MemoryAssertions.Capture) := tag a loaded "loaded_ty_base" [base]

/-- The full datatype case split. In particular a pointer and an array are
checked even though the admitted active values eventually use only integers. -/
def loadedTest (a : MemoryAssertions.Capture) (arr : AstSort) (unspec : Bool)
    (x : Tree) : Option Tree := do
  let bx ← isBase a x
  let ix ← tag a base "base_loaded_int" [vint] (asBase x)
  let px ← tag a base "base_loaded_ptr" [vptr] (asBase x)
  let hasInt ← tag a vint (if unspec then "unspecified_Int" else "specified_Int")
    [if unspec then ctype else .int] (asInt x)
  let hasPtr ← tag a vptr ((if unspec then "unspecified_" else "specified_") ++ "Ptr_PNVI")
    [if unspec then ctype else ptr] (acc vptr "_base_loaded_ptr" "base_loaded_ptr" (asBase x))
  let hasArray ← tag a varray ((if unspec then "unspecified_" else "specified_") ++ arrayName)
    [if unspec then ctype else arr] (asArray x)
  return ite .bool (andT [bx,ix]) hasInt (ite .bool (andT [bx,px]) hasPtr hasArray)

/-- Shape of the actual Common implication, keeping both unspecified tests and
all arms of the indexed selection and range/equality case split. -/
def template (a : MemoryAssertions.Capture) (r : Row) : Option Tree := do
  let arr := AstSort.array (← sortId a .int) (← sortId a base)
  let rd := Tree.ref event r.event
  let src := ua event "rf_inv!155" [rd]
  let w := ua loaded "wval!156" [src]
  let off := app .int "sub" "-" [acc .int "get_index_pnvi" "addr_pnvi"
    (acc addr "get_addr" "ptr_pnvi" (.ref ptr r.pointer)),
    acc .int "get_index_pnvi" "addr_pnvi" (ua addr "addr!159" [src])]
  let arrVal := acc arr ("get_" ++ arrayName) ("specified_" ++ arrayName) (asArray w)
  let sel := app base "select" "select" [arrVal,off]
  let indexed := ite loaded (← isBase a w) w (ctor loaded "loaded_ty_base" [sel])
  let rv := rval rd
  let x := acc .int "get_Int" "specified_Int" (asInt rv)
  let bounds := andT [← loadedTest a arr false rv, b "ge" ">=" [x,ua .int minName],
    b "le" "<=" [x,ua .int maxName]]
  return b "implies" "=>" [guard rd, andT [
    orT [eq (etype src) (ctor eventType "Store"), eq (etype src) (ctor eventType "RMW")],
    ua .bool "same_loc!154" [rd,src],
    ite .bool (orT [← loadedTest a arr true indexed, ← loadedTest a arr true w]) bounds (eq rv indexed),
    guard src]]

def guardTerm : Nat → Tree
  | 3 => ua .bool PointerSupport.decisionName
  | 4 => b "not" "not" [ua .bool PointerSupport.decisionName]
  | _ => b "true" "true" []

def testGroup (a : MemoryAssertions.Capture) (label : String) (slots : List (Nat × Nat))
    (tree : Row → Option Tree) : Bool :=
  ((a.groups.lookup label).any fun xs => xs.map (fun e => (e.aid,e.genericSlot)) == slots &&
    xs.all fun e => e.genericSlot < a.commonCount && e.queueSlot == a.queuePrefix + e.genericSlot &&
      ((a.rows.find? (·.aid == e.aid)).bind tree).any (matchesTree a 40 e.term))

/-- Validate full types, constructor tester identities and operand order in both
clauses and the attached guard, event-type and loaded-read equations. -/
def checkTrees (c : Capture) : Bool :=
  let a := c.ast
  let names := (a.decls.filter (·.op == "uninterpreted")).toList.map (·.name)
  let sorts := a.sorts.toList
  let slots start := (List.range 6).map fun i => (i,start+i)
  inventory c && names == names.eraseDups && sorts == sorts.eraseDups &&
  testGroup a "rf" [(2,180),(5,181)] (template a) &&
  testGroup a "type" (slots 222) (fun r => some <| eq (etype (.ref event r.event))
    (ctor eventType (if r.read then "Load" else "Store"))) &&
  testGroup a "guard" (slots 216) (fun r => some <| eq (guard (.ref event r.event)) (guardTerm r.aid)) &&
  testGroup a "rval" [(2,246),(5,247)] (fun r => some <| eq (rval (.ref event r.event))
    (ctor loaded "loaded_ty_base" [ctor base "base_loaded_int" [.ref vint r.value]]))

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}

/-- Check queue attachment and the static certificate before validating trees.
No RF source is chosen by this structural check. -/
def check {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
    (s : Dependencies.StaticActivity k d g) (m : MemoryAssertions.Capture) (c : Capture) : Bool :=
  c.ast == m && MemoryAssertions.check s m && checkTrees c

/-- Shared static attachment for the subsequent valuation theorem. -/
structure Linked {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
    (s : Dependencies.StaticActivity k d g) (m : MemoryAssertions.Capture) (c : Capture) : Type where
  checked : check s m c = true

def link {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
    (s : Dependencies.StaticActivity k d g) (m : MemoryAssertions.Capture) (c : Capture) :
    Option (Linked s m c) :=
  if h : check s m c then some ⟨h⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf
