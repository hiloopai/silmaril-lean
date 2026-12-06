module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation

open Silmaril.Logic.Smt
open GuardBinding (natural)
open GuardBinding.Semantics.Decision (wireName)
open MemoryAssertions (AstSort Declaration Row)

structure Entry where
  firstId : Nat
  secondId : Nat
  genericSlot : Nat
  queueSlot : Nat
  term : Nat
  deriving DecidableEq

@[expose] def Entry.ends (p : Entry) : Nat × Nat := (p.firstId, p.secondId)

structure Capture where
  ast : MemoryAssertions.Capture
  entries : List Entry

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128 * 1024 then none else
    let some [.list [.atom "same-loc-v1",
      .list [.atom "stage", .atom "generic-cat-after-construction-before-solver-add"],
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "function-key", fn], .list (.atom "queue" :: q), .list [.atom "rows", .list rs],
      .list [.atom "pairs", .list ps], .list [.atom "sorts", .list ss], .list [.atom "decls", .list ds],
      .list [.atom "terms", .list ts]]] := readForms input.toUTF8.data.toList | none
    let ast ← MemoryAssertions.decodePayload fn q rs [] ss ds ts
    let entries ← ps.mapM fun
      | .list [a,b,g,m,t] => do return ⟨← natural a, ← natural b, ← natural g, ← natural m, ← natural t⟩
      | _ => none
    return ⟨ast,entries⟩

inductive Address where
  | base (aid : Nat)
  | max (aid : Nat)
  deriving DecidableEq

/-- A typed read of the exact admitted AST, with index projection explicit in
`indexLe`. Only capture-local reference numbers are erased. -/
inductive Formula where
  | loc (a b : Nat)
  | addrEq (a b : Address)
  | indexLe (a b : Address)
  | conj (a b : Formula)
  | disj (a b : Formula)
  | equal (a b : Formula)
  deriving DecidableEq

private def eventSort : AstSort := .datatype (wireName "Event")
private def addressSort : AstSort := .datatype (wireName "Addr_PNVI")

private def symbol (name : String) : SE := .list [.atom "symbol", .atom name]

private def signature (c : MemoryAssertions.Capture) (d : Declaration) (op sym : String)
    (domain : List AstSort) (range : AstSort) (parameters : List SE := []) : Bool :=
  d.op == op && d.name == wireName sym && d.parameters == parameters &&
    d.domain.map (fun i => c.sorts[i]?) == domain.map some && c.sorts[d.range]? == some range

private def eventName (c : MemoryAssertions.Capture) (r : Row) : Option String := do
  let (d,[]) ← c.app r.event | none
  if d.op == "constructor" && d.domain.isEmpty && d.parameters == [symbol d.name] &&
    c.sorts[d.range]? == some eventSort then some d.name else none

private def event (c : MemoryAssertions.Capture) (i : Nat) : Option Nat :=
  (c.rows.find? fun r => r.event == i).map Row.aid

private def address (c : MemoryAssertions.Capture) (i : Nat) : Option Address := do
  let (d,[e]) ← c.app i | none
  let a ← event c e
  if signature c d "uninterpreted" "addr!159" [eventSort] addressSort then some (.base a)
  else if signature c d "uninterpreted" "addr_max!158" [eventSort] addressSort then some (.max a)
  else none

private def index (c : MemoryAssertions.Capture) (i : Nat) : Option Address := do
  let (d,[a]) ← c.app i | none
  if signature c d "accessor" "get_index_pnvi" [addressSort] .int
      [symbol (wireName "get_index_pnvi"), symbol (wireName "addr_pnvi")] then address c a else none

/-- Interpret only the admitted arities, declarations and full ordered AST
shape. In particular there is no rewrite of `<=`, symmetry, or list order. -/
def formula (c : MemoryAssertions.Capture) : Nat → Nat → Option Formula
  | 0, _ => none
  | n+1, i => do
    let (d,[a,b]) ← c.app i | none
    if signature c d "uninterpreted" "same_loc!154" [eventSort,eventSort] .bool then
      return .loc (← event c a) (← event c b)
    else if signature c d "eq" "=" [addressSort,addressSort] .bool then
      return .addrEq (← address c a) (← address c b)
    else if signature c d "le" "<=" [.int,.int] .bool then
      return .indexLe (← index c a) (← index c b)
    else if signature c d "eq" "=" [.bool,.bool] .bool then
      return .equal (← formula c n a) (← formula c n b)
    else if signature c d "and" "and" [.bool,.bool] .bool then
      return .conj (← formula c n a) (← formula c n b)
    else if signature c d "or" "or" [.bool,.bool] .bool then
      return .disj (← formula c n a) (← formula c n b)
    else none

@[expose] def inside (r w : Nat) : Formula :=
  .conj (.indexLe (.base w) (.base r)) (.indexLe (.base r) (.max w))

@[expose] def rhs (a b : Nat) (ar br : Bool) : Formula :=
  match ar,br with
  | true,true => .addrEq (.base a) (.base b)
  | true,false => inside a b
  | false,true => inside b a
  | false,false => .disj (inside a b) (inside b a)

@[expose] def expected (m : MemoryAssertions.Capture) (p : Entry) : Option Formula := do
  let a ← m.rows.find? (·.aid == p.firstId)
  let b ← m.rows.find? (·.aid == p.secondId)
  return .equal (.loc p.firstId p.secondId) (rhs p.firstId p.secondId a.read b.read)

def orderedPairs (m : MemoryAssertions.Capture) : List (Nat × Nat) :=
  let r := (m.rows.filter Row.read).map Row.aid
  let w := (m.rows.filter (! ·.read)).map Row.aid
  cartesian r r ++ cartesian w w ++ cartesian w r ++ cartesian r w

private def accessorIdentities (c : MemoryAssertions.Capture) : Bool :=
  let unique nm dom range :=
    let ds := c.decls.filter (fun d => d.name == wireName nm)
    ds.size == 1 && ds.all (fun d => signature c d "uninterpreted" nm dom range)
  unique "same_loc!154" [eventSort,eventSort] .bool &&
    unique "addr!159" [eventSort] addressSort && unique "addr_max!158" [eventSort] addressSort

def joins (m : MemoryAssertions.Capture) (c : Capture) : Bool :=
  let a := c.ast
  let events := fun (c : MemoryAssertions.Capture) => c.rows.mapM fun r =>
    (eventName c r).map fun name => (r.aid,r.tid,r.read,name)
  let valid := fun (c : MemoryAssertions.Capture) => (events c).any fun es =>
    let names := es.map fun (_,_,_,name) => name
    names.length == names.eraseDups.length
  a.functionKey == m.functionKey && a.queuePrefix == m.queuePrefix && a.commonCount == m.commonCount &&
    a.genericCount == m.genericCount && a.queueCount == m.queueCount && valid a && valid m &&
    events a == events m && accessorIdentities a && accessorIdentities m &&
    -- `same_loc_asserts` immediately follows the actual `wval` definitions.
    ((m.groups.lookup "wval").bind List.getLast?).any (fun last =>
      c.entries.zipIdx.all fun (p,i) => p.genericSlot == last.genericSlot + 1 + i &&
        p.genericSlot < a.commonCount && p.queueSlot == a.queuePrefix + p.genericSlot) &&
    c.entries.map Entry.ends == orderedPairs m && MemoryAssertions.tablesOk a

@[expose] def Covers (m : MemoryAssertions.Capture) (c : Capture) : Prop :=
  ∀ a ∈ m.rows.map Row.aid, ∀ b ∈ m.rows.map Row.aid, (a,b) ∈ c.entries.map Entry.ends

instance (m : MemoryAssertions.Capture) (c : Capture) : Decidable (Covers m c) := by
  unfold Covers
  infer_instance

structure Linked (m : MemoryAssertions.Capture) (c : Capture) : Type where
  packet : joins m c = true
  covers : Covers m c
  exact : ∀ p ∈ c.entries, (formula c.ast 8 p.term).isSome = true ∧ formula c.ast 8 p.term = expected m p

variable {t : TypedBranch.Capture} {o : Observations} {n : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o n u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {b : TargetBounds.Capture}

/-- Cross-check the pair capture against the already certified memory carrier
and pinned target, then check every pair formula and its queue slot. -/
def link (_ : TargetBounds.Linked s m b) (c : Capture) : Option (Linked m c) :=
  if h : joins m c = true ∧ Covers m c ∧ (∀ p ∈ c.entries,
      (formula c.ast 8 p.term).isSome = true ∧ formula c.ast 8 p.term = expected m p) then
    some ⟨h.1,h.2.1,h.2.2⟩
  else none

structure Valuation where
  baseIndex : Nat → Int
  maxIndex : Nat → Int
  sameLoc : Nat → Nat → Bool

@[expose] def Valuation.index (v : Valuation) : Address → Int
  | .base a => v.baseIndex a
  | .max a => v.maxIndex a

/-- The admitted PNVI address sort is an integer index in a single
constructor. Equality here is address equality, not raw pointer equality. -/
@[expose] def Formula.eval (v : Valuation) : Formula → Bool
  | .loc a b => v.sameLoc a b
  | .addrEq a b => v.index a == v.index b
  | .indexLe a b => decide (v.index a ≤ v.index b)
  | .conj a b => a.eval v && b.eval v
  | .disj a b => a.eval v || b.eval v
  | .equal a b => a.eval v == b.eval v

@[expose] def Holds (v : Valuation) (c : Capture) : Prop :=
  ∀ p ∈ c.entries, (formula c.ast 8 p.term).map (Formula.eval v) = some true

/-- Explicit common-index and four-byte inclusive event span, not an assumed
`same_loc` fact. Discharging this by allocation/BindLet is separate. -/
@[expose] def CommonSlot (v : Valuation) (m : MemoryAssertions.Capture) (base : Int) : Prop :=
  ∀ a ∈ m.rows.map Row.aid, v.baseIndex a = base ∧ v.maxIndex a = base + 3

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation
