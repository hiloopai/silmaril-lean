module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding

open Silmaril.Logic.Smt CoreAdapter

inductive TermSort where
  | bool | int | loadedInt | ctype | basicType | integerType | integerBase
  deriving DecidableEq

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

def hexBytes : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
    let v := (← hexDigit a) * 16 + (← hexDigit b)
    return v.toUInt8 :: (← hexBytes rest)
  | _ => none

def hex (s : String) : Option (List UInt8) := do
  let 'h' :: cs := s.toList | none
  if cs.isEmpty then none else hexBytes cs

def parseSort : SE → Option TermSort
  | .atom "bool" => some .bool
  | .atom "int" => some .int
  | .list [.atom "datatype", .atom "h4c6f616465645f496e74"] => some .loadedInt
  | .list [.atom "datatype", .atom "h4374797065"] => some .ctype
  | .list [.atom "datatype", .atom "h426173696354797065"] => some .basicType
  | .list [.atom "datatype", .atom "h496e746567657254797065"] => some .integerType
  | .list [.atom "datatype", .atom "h496e74656765724261736554797065"] => some .integerBase
  | _ => none

/-- Constructor names are symbol bytes, not a pretty-printed term. -/
def constructorSignature : String → Option (List TermSort × TermSort)
  | "h62617369635f7479" => some ([.basicType], .ctype) -- basic_ty
  | "h626f6f6c5f697479" => some ([], .integerType) -- bool_ity
  | "h696e745f69627479" => some ([], .integerBase) -- int_ibty
  | "h696e74656765725f627479" => some ([.integerType], .basicType) -- integer_bty
  | "h7369676e65645f697479" => some ([.integerBase], .integerType) -- signed_ity
  | "h7370656369666965645f496e74" => some ([.int], .loadedInt) -- specified_Int
  | "h756e7370656369666965645f496e74" => some ([.ctype], .loadedInt) -- unspecified_Int
  | _ => none

def eq (x y : SE) : SE := .list [.atom "eq", x, y]
def neg (x : SE) : SE := .list [.atom "not", x]
def conj (x y : SE) : SE := .list [.atom "and", x, y]

/-- Check the finite term grammar and datatype signatures of the transcript.
This does not interpret a named constant or evaluate any of the terms. -/
def sortOf : Nat → SE → Option TermSort
  | 0, _ => none
  | _+1, .atom "true" | _+1, .atom "false" => some .bool
  | _+1, .list [.atom "numeral", .atom n] => do
    let z ← n.toInt?
    if toString z == n then some .int else none
  | _+1, .list [.atom "const", .atom n, t] => do
    let _ ← hex n
    parseSort t
  | fuel+1, .list (.atom op :: args) => do
    let sorted := args.mapM (sortOf fuel)
    match op, args with
    | "ctor", .atom n :: t :: xs => do
      let (domain, target) ← constructorSignature n
      if parseSort t == some target && xs.mapM (sortOf fuel) == some domain then some target else none
    | "field", [.atom "h6765745f496e74", .atom "int", x] => -- get_Int
      if sortOf fuel x == some .loadedInt then some .int else none
    | "is", [.atom n, x] =>
      if (n == "h7370656369666965645f496e74" || n == "h756e7370656369666965645f496e74") &&
          sortOf fuel x == some .loadedInt then some .bool else none
    | "not", [_] => if sorted == some [.bool] then some .bool else none
    | "and", _ | "or", _ => do
      if (← sorted).all (· == .bool) then some .bool else none
    | "xor", [_,_] | "implies", [_,_] => if sorted == some [.bool,.bool] then some .bool else none
    | "le", [_,_] =>
      if sorted == some [.int,.int] then some .bool else none
    | "add", _ :: _ :: _ | "mul", _ :: _ :: _ => do
      if (← sorted).all (· == .int) then some .int else none
    | "sub", [_,_] | "mod", [_,_] => if sorted == some [.int,.int] then some .int else none
    | "eq", [_,_] => do
      let [l,r] ← sorted | none
      if l == r then some .bool else none
    | "ite", [_,_,_] => do
      let [.bool,l,r] ← sorted | none
      if l == r then some l else none
    | _, _ => none
  | _, _ => none

structure Clause where
  slot : Nat
  constructed : SE
  queued : SE

structure Capture where
  functionKey : Digest × Nat
  branchPath : Path
  branchUid : Nat
  conditionUid : Nat
  positive : SE
  negative : SE
  decision : Clause
  support : List Clause
  loads : List (Nat × SE)

def natural : SE → Option Nat
  | .atom n => do
    let v ← n.toNat?
    if toString v == n then some v else none
  | _ => none

def clause (slot raw queued : SE) : Option Clause := do
  if sortOf 64 raw == some .bool && sortOf 64 queued == some .bool then
    return ⟨← natural slot, raw, queued⟩
  else none

def load : SE → Option (Nat × SE)
  | .list [.atom "load", id, value@(.list [.atom "const", _, _])] => do
    if sortOf 64 value == some .loadedInt then return (← natural id, value) else none
  | _ => none

/-- Terms obtained at construction (`constructed`) are not solver assertions.
The `queued` member of each clause is the same slot in the simplified BindLet
list that the pinned runner later passes to `Solver.add`. -/
def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128 * 1024 then none else pure ()
  let some [.list [.atom "guard-v1", .list [.atom "pin", .atom pin],
    .list [.atom "function-key", fk, .atom digest], .list [.atom "branch", .list path, uid, cuid],
    .list [.atom "constructed", pos, neg], .list [.atom "forwarded-bind-let", i, raw, queued],
    .list [.atom "scoped-support", .list support], .list [.atom "loads", .list loads]]] :=
      readForms input.toUTF8.data.toList | none
  let dg ← hex digest
  if pin != TypedProfile.commit || dg.length != 16 || sortOf 64 pos != some .bool ||
      sortOf 64 neg != some .bool || support.length > 48 then none else pure ()
  let support ← support.mapM fun
    | .list [.atom "bind-let", j, a, b] => clause j a b
    | _ => none
  return ⟨(⟨dg⟩, ← natural fk), ← path.mapM natural, ← natural uid, ← natural cuid,
    pos, neg, ← clause i raw queued, support, ← loads.mapM load⟩

structure Scope where
  outer : SE
  inner : SE
  tail : SE

def Scope.wrap (s : Scope) (g : SE) : SE := conj s.outer (conj s.inner (conj g s.tail))

def scopeOf : SE → Option Scope
  | .list [.atom "and", a, .list [.atom "and", b, .list [.atom "and", _, d]]] => some ⟨a,b,d⟩
  | _ => none

def rhsOf (decision : SE) : SE → Option SE
  | .list [.atom "eq", lhs, rhs] =>
    if lhs == decision && sortOf 64 rhs == some .bool then some rhs else none
  | _ => none

def selectedBranch (c : TypedBranch.Capture) (p : Path) : Bool :=
  match Skeleton.atPath p c.reader.source with
  | some (.mk _ (.if_ (.mk _ .boolean (.sym _)) _ _)) =>
    (p ++ [0]).isPrefixOf c.reader.yesPath && (p ++ [1]).isPrefixOf c.reader.noPath
  | _ => false

def upstreamId (bs : List Skeleton.Binding) (id : Nat) : Option Nat :=
  (bs.find? (fun b => b.2.aid == id)).map fun b => b.1.aid

def rowGuard (u : Skeleton.Upstream) (bs : List Skeleton.Binding) (id : Nat) : Option SE := do
  let id ← upstreamId bs id
  return (← u.rows.find? (fun row => row.id == id)).guard

def isNamed : SE → Bool
  | .list [.atom "const", .atom _, _] => true
  | _ => false

def names : Nat → SE → List SE
  | 0, _ => []
  | fuel+1, e => if isNamed e then [e] else match e with
    | .list xs => xs.flatMap (names fuel)
    | .atom _ => []

/-- Positive syntactic dependency through left-hand named definitions. `and`
and implication consequents identify targets without dropping the scopes from
the captured clause. XOR terms are choice constraints, not equalities. -/
def targets : Nat → SE → List SE
  | 0, _ => []
  | _+1, .list [.atom "eq", lhs, _] => if isNamed lhs then [lhs] else []
  | fuel+1, .list [.atom "implies", _, rhs] => targets fuel rhs
  | fuel+1, .list (.atom "and" :: xs) => xs.flatMap (targets fuel)
  | fuel+1, e@(.list (.atom "xor" :: _)) => names fuel e
  | _+1, _ => []

def grow (clauses : List (List SE × List SE)) : Nat → List SE → List SE
  | 0, needed => needed
  | fuel+1, needed =>
    let next := clauses.foldl (fun ns (lhs, rhs) =>
      if lhs.any ns.contains then (ns ++ rhs).eraseDups else ns) needed
    if next.length == needed.length then next else grow clauses fuel next

/-- This cone is used only to check a positive syntactic link. Its coverage of
all upstream assumptions and the meaning of each term remain separate issues. -/
def dependencyCone (g : Capture) (rhs : SE) : List SE :=
  let cs := g.support.map fun a => (targets 64 a.constructed, names 64 a.constructed)
  grow cs (cs.length + 1) (names 64 rhs).eraseDups

def wellNamedDecision : SE → Bool
  | .list [.atom "const", .atom n, .atom "bool"] => (hex n).isSome
  | _ => false

def distinctSlots (g : Capture) : Prop := (g.decision.slot :: g.support.map Clause.slot).Nodup
instance (g : Capture) : Decidable (distinctSlots g) := inferInstanceAs (Decidable (List.Nodup _))

variable {c : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Skeleton.Emission}

/-- Structural link only. `rawRhs` and `queuedRhs` are retained separately;
no equality between their evaluations, or interpretation of the load-derived
bindings, is assumed by this certificate. -/
structure Linked (k : Skeleton.Certificate c o first u es) (g : Capture) where
  scope : Scope
  rawRhs : SE
  queuedRhs : SE
  guardLoadId : Nat
  resultLoadId : Nat
  guardLoad : SE
  resultLoad : SE
  function : g.functionKey = c.projection.reader.key
  typedPath : selectedBranch c g.branchPath = true
  distinctUids : (g.branchUid :: g.conditionUid :: es.map Skeleton.Emission.uid).Nodup
  named : wellNamedDecision g.positive = true
  negative : g.negative = neg g.positive
  raw : g.decision.constructed = eq g.positive rawRhs
  queued : g.decision.queued = eq g.positive queuedRhs
  yes : rowGuard u k.bindings k.shape.body.yes.id = some (scope.wrap g.positive)
  no : rowGuard u k.bindings k.shape.body.no.id = some (scope.wrap g.negative)
  guardId : upstreamId k.bindings k.shape.body.guard.id = some guardLoadId
  resultId : upstreamId k.bindings k.shape.body.result.id = some resultLoadId
  loadRows : g.loads.Perm [(guardLoadId,guardLoad), (resultLoadId,resultLoad)]
  loadValues : guardLoad ≠ resultLoad ∧ sortOf 64 guardLoad = some .loadedInt ∧
    sortOf 64 resultLoad = some .loadedInt
  slots : distinctSlots g
  decisionUse : (dependencyCone g rawRhs).contains guardLoad = true

def link (k : Skeleton.Certificate c o first u es) (g : Capture) : Option (Linked k g) :=
  match h₁ : upstreamId k.bindings k.shape.body.guard.id,
      h₂ : upstreamId k.bindings k.shape.body.result.id with
  | some gi, some ri => do
    let gv ← g.loads.lookup gi
    let rv ← g.loads.lookup ri
    let s ← (rowGuard u k.bindings k.shape.body.yes.id).bind scopeOf
    let a ← rhsOf g.positive g.decision.constructed
    let b ← rhsOf g.positive g.decision.queued
    if hs : g.functionKey = c.projection.reader.key ∧ selectedBranch c g.branchPath = true ∧
        (g.branchUid :: g.conditionUid :: es.map Skeleton.Emission.uid).Nodup ∧
        wellNamedDecision g.positive = true ∧ g.negative = neg g.positive then
      if hd : g.decision.constructed = eq g.positive a ∧ g.decision.queued = eq g.positive b ∧
          rowGuard u k.bindings k.shape.body.yes.id = some (s.wrap g.positive) ∧
          rowGuard u k.bindings k.shape.body.no.id = some (s.wrap g.negative) then
        if hl : g.loads.Perm [(gi,gv),(ri,rv)] ∧ distinctSlots g ∧ (dependencyCone g a).contains gv = true then
          if ht : gv ≠ rv ∧ sortOf 64 gv = some .loadedInt ∧ sortOf 64 rv = some .loadedInt then
            some ⟨s, a, b, gi, ri, gv, rv, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
              hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, h₁, h₂, hl.1, ht, hl.2.1, hl.2.2⟩
          else none
        else none
      else none
    else none
  | _, _ => none

/-- The same named decision of the forwarded clause occurs with opposite
polarity under exactly the same guards on the two actual arm rows. -/
theorem Linked.armGuards {k : Skeleton.Certificate c o first u es} {g : Capture} (h : Linked k g) :
    g.decision.queued = eq g.positive h.queuedRhs ∧
    rowGuard u k.bindings k.shape.body.yes.id = some (h.scope.wrap g.positive) ∧
    rowGuard u k.bindings k.shape.body.no.id = some (h.scope.wrap (neg g.positive)) :=
  ⟨h.queued, h.yes, h.negative ▸ h.no⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding
