module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Boolean.Defs

/-! # Local contexts in the typed dependency table

The existing `certify` checks the core rules. The context-aware table also
checks a bounded singleton discharge and the actual specified-recognizer
conflict; neither a hypothesis nor a scoped contradiction is an input. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

open Silmaril.Logic.Smt

abbrev Context := List (Nat × Nat)

structure Entry where
  ref : Nat
  context : Context
  sources : List Asserted.Source
  deriving DecidableEq

abbrev Table := List (Nat × Entry)

def Context.Holds (ns : Array Node) (m : Model) (c : Context) : Prop :=
  ∀ pair ∈ c, Replay.Holds ns m pair.2

def TableHolds (ns : Array Node) (m : Model) (rows : Table) : Prop :=
  ∀ n e, (n,e) ∈ rows → e.context.Holds ns m → Replay.Holds ns m e.ref

def SupportedTable (p : LinkedPacket) (ns : Array Node) (m : Model) (rows : Table) : Prop :=
  ∀ n e, (n,e) ∈ rows → e.context.Holds ns m → InputsOn p m e.sources → Replay.Holds ns m e.ref

def usable (ctx : Context) (e : Entry) : Bool := e.context.all (fun h => ctx.contains h)

def available (ctx : Context) : Table → Entries
  | [] => []
  | (n,e) :: es => if usable ctx e then (n,e.ref) :: available ctx es else available ctx es

structure Parent (table : Table) where
  ordinal : Nat
  entry : Entry
  found : table.lookup ordinal = some entry

def parent (table : Table) (n : Nat) : Option (Parent table) :=
  match h : table.lookup n with
  | none => none
  | some e => some ⟨n,e,h⟩

inductive Rule where
  | core (r : Replay.Rule)
  | hypothesis
  | recognizerCongr (premise : Nat)
  | getIntReduce
  | clockLtNotLe
  | clockLeRefl
  | coClockSign (a b : Nat)
  | coClockZeroTriangle (a : Nat)
  | coClockGtNotLe (a : Nat)
  | pnviDifferenceOrder (x y pivot : Nat)
  | pnviIndexTriangleLE (x y : Nat)
  | pnviIndexTriangleGE (x y : Nat)
  | pnviOffsetOrder (x pivot top : Nat)
  | pnviOffsetTriangleGE (top pivot : Nat)
  | pnviAddressEta (a : Nat)
  | pnviAddressIndexCtor (i : Nat)
  | getIntCongr (premise : Nat)
  | specifiedConflict (hypothesis equality : Nat)
  | dischargeOne (premise : Nat)
  | boolHypothesis
  | eventTesterReflect (ordinal operand ctor tester equality negative : Nat)
  | dischargeTwo (conflict negative positive : Nat)
  | loadedCoverage (specified unspecified : Nat)
  | dischargeNegated (premise : Nat)
  | pnviHypothesis
  | pnviTransThree (first second third : Nat)
  | pnviDisjoint (premise : Nat)
  | dischargeNot (premise : Nat)
  | iffTrue (premise : Nat)
  | rewriteEqTrue
  | mp (fact relation : Nat)
  | propositional (parents : List Nat)
  | splitProp (parents : List Nat)
  | boolCongr (positions : List (Option Nat))

structure Row where
  ordinal : Nat
  conclusion : Nat
  rule : Rule

def rule : SE → Option Rule
  | .list [.atom "hypothesis"] => some .hypothesis
  | .list [.atom "bool-hypothesis"] => some .boolHypothesis
  | .list [.atom "discharge-two", p,n,t] =>
      return .dischargeTwo (← TypedOr.nat p) (← TypedOr.nat n) (← TypedOr.nat t)
  | .list [.atom "event-reflect", i,x,c,t,e,n] =>
      return .eventTesterReflect (← TypedOr.nat i) (← TypedOr.nat x) (← TypedOr.nat c)
        (← TypedOr.nat t) (← TypedOr.nat e) (← TypedOr.nat n)
  | .list [.atom "loaded-coverage", a,b] => return .loadedCoverage (← TypedOr.nat a) (← TypedOr.nat b)
  | .list [.atom "discharge-negated", p] => .dischargeNegated <$> TypedOr.nat p
  | .list [.atom "get-int-reduce"] => some .getIntReduce
  | .list [.atom "clock-lt-not-le"] => some .clockLtNotLe
  | .list [.atom "clock-le-refl"] => some .clockLeRefl
  | .list [.atom "co-clock-sign", a, b] => return .coClockSign (← TypedOr.nat a) (← TypedOr.nat b)
  | .list [.atom "co-clock-zero-triangle", a] => return .coClockZeroTriangle (← TypedOr.nat a)
  | .list [.atom "co-clock-gt-not-le", a] => return .coClockGtNotLe (← TypedOr.nat a)
  | .list [.atom "pnvi-difference-order", x, y, p] =>
      return .pnviDifferenceOrder (← TypedOr.nat x) (← TypedOr.nat y) (← TypedOr.nat p)
  | .list [.atom "pnvi-index-triangle-le", x, y] => return .pnviIndexTriangleLE (← TypedOr.nat x) (← TypedOr.nat y)
  | .list [.atom "pnvi-index-triangle-ge", x, y] => return .pnviIndexTriangleGE (← TypedOr.nat x) (← TypedOr.nat y)
  | .list [.atom "pnvi-offset-order", x, p, t] => return .pnviOffsetOrder (← TypedOr.nat x) (← TypedOr.nat p) (← TypedOr.nat t)
  | .list [.atom "pnvi-offset-triangle-ge", t, p] => return .pnviOffsetTriangleGE (← TypedOr.nat t) (← TypedOr.nat p)
  | .list [.atom "pnvi-address-eta", a] => return .pnviAddressEta (← TypedOr.nat a)
  | .list [.atom "pnvi-address-index-ctor", i] => return .pnviAddressIndexCtor (← TypedOr.nat i)
  | .list [.atom "get-int-congr", p] => .getIntCongr <$> TypedOr.nat p
  | .list [.atom "recognizer-congr", p] => .recognizerCongr <$> TypedOr.nat p
  | .list [.atom "specified-conflict", h, e] => return .specifiedConflict (← TypedOr.nat h) (← TypedOr.nat e)
  | .list [.atom "pnvi-hypothesis"] => some .pnviHypothesis
  | .list [.atom "pnvi-trans-three", a,b,c] =>
      return .pnviTransThree (← TypedOr.nat a) (← TypedOr.nat b) (← TypedOr.nat c)
  | .list [.atom "pnvi-disjoint", p] => .pnviDisjoint <$> TypedOr.nat p
  | .list [.atom "discharge-not", p] => .dischargeNot <$> TypedOr.nat p
  | .list [.atom "discharge-one", p] => .dischargeOne <$> TypedOr.nat p
  | .list [.atom "iff-true", p] => .iffTrue <$> TypedOr.nat p
  | .list [.atom "rewrite-eq-true"] => some .rewriteEqTrue
  | .list [.atom "mp", p, q] => return .mp (← TypedOr.nat p) (← TypedOr.nat q)
  | .list (.atom "propositional" :: ps) => .propositional <$> ps.mapM TypedOr.nat
  | .list (.atom "split-prop" :: ps) => .splitProp <$> ps.mapM TypedOr.nat
  | .list (.atom "bool-congr" :: ps) => .boolCongr <$> ps.mapM (fun
      | .atom "skip" => some none
      | t => some <$> TypedOr.nat t)
  | t => .core <$> Replay.rule t

def row : SE → Option Row
  | .list [.atom "node", n, c, r] => return ⟨← TypedOr.nat n, ← TypedOr.nat c, ← rule r⟩
  | _ => none

def notKey : SE := .list [.atom "op", .atom "not", .list [boolSort], boolSort]
def notTerm (x : SE) : SE := .list [boolSort, notKey, .list [x]]
def trueTerm : SE := .list [boolSort, .list [.atom "op", .atom "true", .list [], boolSort], .list []]
def falseTerm : SE := .list [boolSort, .list [.atom "op", .atom "false", .list [], boolSort], .list []]
def ctorTerm (x : SE) : SE := .list [loadedSort, specifiedCtor, .list [x]]

def extendConnective (ns : Array Node) (op : String) (k : SE) (refs : List SE) :
    Option (Array Node) := do
  guard ((← TypedOr.nat k) == ns.size && 2 ≤ refs.length)
  guard (op != "implies" || refs.length == 2)
  let ids ← refs.mapM TypedOr.nat
  let args ← ids.mapM fun i => ns[i]?
  guard (args.all fun a => a.ty == boolSort)
  let key := SE.list [.atom "op", .atom op, .list [boolSort,boolSort], boolSort]
  let weight : Nat := args.foldl (fun n t => n + t.weight) 1
  guard (weight ≤ 65536)
  return ns.push ⟨boolSort,key,ids,weight,.list [boolSort,key,.list (args.map Node.expanded)]⟩

def extendCoClock (base ns : Array Node) (mode : String) (k a b : SE) : Option (Array Node) := do
  guard ((← TypedOr.nat k) == ns.size)
  let x ← TypedOr.nat a
  let y ← TypedOr.nat b
  let l ← ns[x]?
  let r ← ns[y]?
  guard (l.ty == intSort && r.ty == intSort && l.weight + r.weight < 65536)
  let result ← match mode with
    | "mul" => do
      guard (x < base.size && y < base.size && l.expanded == intLitTerm "-1" && r.key == coClockKey)
      pure (intSort, intBinKey mode)
    | "add" => do
      guard (x < base.size && l.key == coClockKey && (coClockNegOperand r.expanded).isSome)
      pure (intSort, intBinKey mode)
    | "le" => do
      guard (y < base.size && r.expanded == intLitTerm "0" && (coClockDiffOperands l.expanded).isSome)
      pure (boolSort, clockCmpKey mode)
    | "le-zero" => do
      guard (x < base.size && y < base.size && l.key == coClockKey && r.expanded == intLitTerm "0")
      pure (boolSort, clockCmpKey "le")
    | _ => none
  let (ty,key) := result
  return ns.push ⟨ty,key,[x,y],l.weight+r.weight+1,.list [ty,key,.list [l.expanded,r.expanded]]⟩

def extendPnviIndex (base ns : Array Node) (mode : String) (k a b : SE) : Option (Array Node) := do
  guard ((← TypedOr.nat k) == ns.size)
  let x ← TypedOr.nat a
  let y ← TypedOr.nat b
  let l ← ns[x]?
  let r ← ns[y]?
  guard (l.ty == intSort && r.ty == intSort && l.weight + r.weight < 65536)
  let index (n : Node) := (pnviIndexOperand n.expanded).isSome
  let result ← match mode with
    | "mul" => do
      guard (x < base.size && l.expanded == intLitTerm "-1" && index r)
      pure (intSort, intBinKey mode)
    | "add" => do
      guard (index l && (pnviIndexNegOperand r.expanded).isSome)
      pure (intSort, intBinKey mode)
    | "le" | "ge" => do
      guard (y < base.size && r.expanded == intLitTerm "0" && (pnviIndexDiffOperands l.expanded).isSome)
      pure (boolSort, clockCmpKey mode)
    | "offset" => do
      guard (x < base.size && l.expanded == intLitTerm "3" && index r)
      pure (intSort, intBinKey "add")
    | "offset-neg" => do
      guard (x < base.size && l.expanded == intLitTerm "-1" && (pnviOffsetOperand r.expanded).isSome)
      pure (intSort, intBinKey "mul")
    | "offset-diff" => do
      guard (index l && (pnviOffsetNegOperand r.expanded).isSome)
      pure (intSort, intBinKey "add")
    | "offset-ge" => do
      guard (y < base.size && r.expanded == intLitTerm "0" && (pnviOffsetDiffOperands l.expanded).isSome)
      pure (boolSort, clockCmpKey "ge")
    | _ => none
  let (ty,key) := result
  return ns.push ⟨ty,key,[x,y],l.weight+r.weight+1,.list [ty,key,.list [l.expanded,r.expanded]]⟩

def extendPnviAccess (base ns : Array Node) (result key domain : SE) (k head arg : SE) :
    Option (Array Node) := do
  guard ((← TypedOr.nat k) == ns.size)
  let anchor ← base[← TypedOr.nat head]?
  let i ← TypedOr.nat arg
  let n ← ns[i]?
  let [source] := anchor.kids | none
  let a ← base[source]?
  guard (anchor.ty == result && anchor.key == key && a.ty == domain && n.ty == domain && n.weight < 65536)
  return ns.push ⟨result,key,[i],n.weight+1,.list [result,key,.list [n.expanded]]⟩

/-- Extension operands are earlier typed references, including earlier Boolean
extensions. The accessor extension borrows a head from an installed
application; the only constructor extension is the exact nullary PNVI null
role, used by the schema-checked disjointness step. -/
def extend (pnvi : Bool) (base ns : Array Node) : SE → Option (Array Node)
  | t@(.list [.atom "eq", _, _, _]) => Replay.extend ns ns t
  | .list [.atom "get-int", k, head, arg] => do
      guard ((← TypedOr.nat k) == ns.size)
      let source ← base[← TypedOr.nat head]?
      let i ← TypedOr.nat arg
      let n ← base[i]?
      guard (source.ty == intSort && source.key == getIntKey && n.ty == loadedSort &&
        n.key == specifiedCtor && n.weight < 65536)
      return ns.push ⟨intSort,getIntKey,[i],n.weight + 1,getIntTerm n.expanded⟩
  | .list [.atom "clock-le", k, a, b] => do
      guard ((← TypedOr.nat k) == ns.size)
      let x ← TypedOr.nat a
      let y ← TypedOr.nat b
      let l ← base[x]?
      let r ← base[y]?
      guard (l.ty == intSort && r.ty == intSort && l.key == clockKey && r.key == clockKey &&
        l.weight + r.weight < 65536)
      return ns.push ⟨boolSort,clockCmpKey "le",[x,y],l.weight+r.weight+1,clockCmp "le" l.expanded r.expanded⟩
  | .list [.atom "co-clock-mul", k, a, b] => extendCoClock base ns "mul" k a b
  | .list [.atom "co-clock-add", k, a, b] => extendCoClock base ns "add" k a b
  | .list [.atom "co-clock-le", k, a, b] => extendCoClock base ns "le" k a b
  | .list [.atom "co-clock-le-zero", k, a, b] => extendCoClock base ns "le-zero" k a b
  | .list [.atom "pnvi-index-mul", k, a, b] => extendPnviIndex base ns "mul" k a b
  | .list [.atom "pnvi-index-add", k, a, b] => extendPnviIndex base ns "add" k a b
  | .list [.atom "pnvi-index-le", k, a, b] => extendPnviIndex base ns "le" k a b
  | .list [.atom "pnvi-index-ge", k, a, b] => extendPnviIndex base ns "ge" k a b
  | .list [.atom "pnvi-index-offset", k, a, b] => extendPnviIndex base ns "offset" k a b
  | .list [.atom "pnvi-index-offset-neg", k, a, b] => extendPnviIndex base ns "offset-neg" k a b
  | .list [.atom "pnvi-index-offset-diff", k, a, b] => extendPnviIndex base ns "offset-diff" k a b
  | .list [.atom "pnvi-index-offset-ge", k, a, b] => extendPnviIndex base ns "offset-ge" k a b
  | .list [.atom "pnvi-pointer-address", k, head, arg] => do
      guard pnvi
      guard ((← TypedOr.nat arg) < base.size)
      extendPnviAccess base ns pnviAddrSort pnviGetAddrKey pnviSort k head arg
  | .list [.atom "pnvi-address-index", k, head, arg] => do
      guard pnvi
      extendPnviAccess base ns intSort pnviIndexKey pnviAddrSort k head arg
  | .list [.atom "pnvi-address-ctor", k, head, arg] => do
      guard pnvi
      extendPnviAccess base ns pnviAddrSort pnviAddrCtor intSort k head arg
  | .list [.atom "event-test", k, i, r] => do
      guard ((← TypedOr.nat k) == ns.size)
      let ordinal ← TypedOr.nat i
      let ref ← TypedOr.nat r
      let source ← base[ref]?
      guard (ordinal < 6 && source.ty == eventSort && source.weight < 65536)
      let key := SE.list [.atom "is", eventKey, .atom (toString ordinal)]
      return ns.push ⟨boolSort,key,[ref],source.weight + 1,eventTester (toString ordinal) source.expanded⟩
  | .list [.atom "pnvi-null", k] => do
      guard (pnvi && (← TypedOr.nat k) == ns.size)
      return ns.push ⟨pnviSort,pnviNull,[],1,pnviNullTerm⟩
  | .list [.atom "not", k, r] => do
      guard ((← TypedOr.nat k) == ns.size)
      let i ← TypedOr.nat r
      let n ← ns[i]?
      guard (decide (n.ty = boolSort))
      return ns.push ⟨boolSort, notKey, [i], n.weight + 1, notTerm n.expanded⟩
  | .list (.atom "and" :: k :: refs) => extendConnective ns "and" k refs
  | .list (.atom "or" :: k :: refs) => extendConnective ns "or" k refs
  | .list (.atom "implies" :: k :: refs) => extendConnective ns "implies" k refs
  | _ => none

def decode (p : LinkedPacket) (bytes : ByteArray) : Option (Array Node × List Row × Nat) := do
  guard (bytes.size ≤ 65536 && wireBytes bytes)
  let some [.list [.atom "typed-or-scoped-replay-v1", .list [.atom "goal", g],
    .list (.atom "terms" :: terms), .list (.atom "nodes" :: nodes)]] := readForms bytes.data.toList | none
  let accessorTerms := terms.filter fun
    | .list (.atom "get-int" :: _) => true
    | _ => false
  guard (accessorTerms.length ≤ 1)
  let pnvi := p.packet.datatypes.contains pnviSchema && p.packet.datatypes.contains pnviAddrSchema
  let nullTerms := terms.filter fun
    | .list (.atom "pnvi-null" :: _) => true
    | _ => false
  guard (nullTerms.length ≤ 1)
  return (← terms.foldlM (extend pnvi p.nodes) p.nodes, ← nodes.mapM row, ← TypedOr.nat g)

structure Recognizer (ns : Array Node) (ref : Nat) where
  operandRef : Nat
  operand : SE
  represented : meaning ns ref = some (recognized operand)

def recognizer (ns : Array Node) (ref : Nat) : Option (Recognizer ns ref) := do
  let n ← ns[ref]?
  let [i] := n.kids | none
  let x ← ns[i]?
  guard (decide (n.key = specifiedRecognizer ∧ x.ty = loadedSort))
  if h : meaning ns ref = some (recognized x.expanded) then some ⟨i,x.expanded,h⟩ else none

def getIntOperand (ns : Array Node) (i : Nat) : Option Nat := do
  let n ← ns[i]?
  let [x] := n.kids | none
  let arg ← ns[x]?
  guard (n.ty == intSort && n.key == getIntKey && arg.ty == loadedSort)
  return x

def coreContext (prev : Table) : Replay.Rule → Option Context
  | .asserted => some []
  | .andElim p _ | .symm p => return (← prev.lookup p).context
  | .transTwo p q => return (← prev.lookup p).context ++ (← prev.lookup q).context

structure QuotedParent (ns : Array Node) (prev : Table) where
  parent : Parent prev
  quoted : Boolean.Reified ns parent.entry.ref

def QuotedParent.locals {ns : Array Node} {prev : Table} (p : QuotedParent ns prev) : Context :=
  p.parent.entry.context

/-- Ordered argument comparison for Boolean `and`/`or`. Unchanged
arguments have identical refs; all other arguments use the stated earlier
parent with exactly those oriented operand refs. A supplied reflexive
parent is still recorded and contributes its context and support. -/
inductive BoolAlignment (ns : Array Node) (prev : Table) : List SE → List SE → Type where
  | nil : BoolAlignment ns prev [] []
  | same {xs ys} (x : SE) (tail : BoolAlignment ns prev xs ys) : BoolAlignment ns prev (x::xs) (x::ys)
  | proved {xs ys} (x y : SE) (edge : Parent prev)
      (eq : meaning ns edge.entry.ref = some (eqTerm boolSort x y))
      (tail : BoolAlignment ns prev xs ys) : BoolAlignment ns prev (x::xs) (y::ys)

def BoolAlignment.parents {ns prev xs ys} : BoolAlignment ns prev xs ys → List (Parent prev)
  | .nil => []
  | .same _ tail => tail.parents
  | .proved _ _ edge _ tail => edge :: tail.parents

def align (ns : Array Node) (prev : Table) : List Nat → List Nat → List (Option Nat) →
    Option ((xs : List SE) × (ys : List SE) × BoolAlignment ns prev xs ys)
  | [], [], [] => some ⟨[],[],.nil⟩
  | x::xs, y::ys, pos::ps => do
      let l ← meaning ns x
      let r ← meaning ns y
      let ⟨_,_,tl⟩ ← align ns prev xs ys ps
      match pos with
      | none =>
          guard (x == y)
          return ⟨_,_,.same l tl⟩
      | some ord =>
          let edge ← parent prev ord
          let eqn ← ns[edge.entry.ref]?
          guard (eqn.kids == [x,y])
          if h : meaning ns edge.entry.ref = some (eqTerm boolSort l r) then
            return ⟨_,_,.proved l r edge h tl⟩
          else none
  | _,_,_ => none

def boolConnectiveHead (op : String) : SE := .list [.atom "op", .atom op, .list [boolSort,boolSort],boolSort]
def boolConnective (op : String) (xs : List SE) : SE := .list [boolSort,boolConnectiveHead op,.list xs]

/-- A witness for an exact rule with context computed from its checked
parents. Only explicit discharge rules remove local assumptions. -/
def coClockLEZero (a : SE) : SE := clockCmp "le" (coClockTerm a) (intLitTerm "0")

/-- Ordered clause for `a ≤ 0 ∨ ¬(b ≤ 0) ∨ ¬(a - b ≤ 0)`. -/
def coClockSignClause (a b : SE) : SE := boolConnective "or"
  [coClockLEZero a, notTerm (coClockLEZero b), notTerm (coClockDiffLE a b)]

def coClockZeroTriangleClause (a : SE) : SE := boolConnective "or"
  [notTerm (eqTerm intSort (intLitTerm "0") (coClockTerm a)), coClockLEZero a]

def coClockGtNotLeTerm (a : SE) : SE := eqTerm boolSort
  (clockCmp "gt" (coClockTerm a) (intLitTerm "0")) (notTerm (coClockLEZero a))

def pnviDifferenceOrderClause (x y pivot : SE) : SE := boolConnective "or"
  [notTerm (pnviIndexBound "ge" x pivot), notTerm (pnviIndexBound "le" y pivot), pnviIndexBound "ge" x y]

def pnviIndexTriangleClause (x y : SE) : SE := boolConnective "or"
  [notTerm (eqTerm intSort (pnviIndexTerm x) (pnviIndexTerm y)), pnviIndexBound "le" x y]

def pnviIndexTriangleGEClause (x y : SE) : SE := boolConnective "or"
  [notTerm (eqTerm intSort (pnviIndexTerm x) (pnviIndexTerm y)), pnviIndexBound "ge" x y]

def pnviOffsetOrderClause (x pivot top : SE) : SE := boolConnective "or"
  [notTerm (pnviIndexBound "le" x pivot), notTerm (pnviIndexOffsetGE top pivot), pnviIndexBound "le" x top]

def pnviOffsetTriangleGEClause (top pivot : SE) : SE := boolConnective "or"
  [notTerm (eqTerm intSort (pnviIndexTerm top) (pnviIndexOffset pivot)), pnviIndexOffsetGE top pivot]

def pnviAddressEtaTerm (a : SE) : SE := eqTerm pnviAddrSort a (pnviAddrTerm (pnviIndexTerm a))
def pnviAddressIndexCtorTerm (i : SE) : SE := eqTerm intSort i (pnviIndexTerm (pnviAddrTerm i))

inductive Checked (p : LinkedPacket) (ns : Array Node) (prev : Table) (out : Nat) : Context → Type where
  | core {ctx} (edge : Replay.Checked p ns (available ctx prev) out) : Checked p ns prev out ctx
  | hyp (n : Nat) : Checked p ns prev out [(n,out)]
  | congr (e : Parent prev) (x y : SE)
      (premise : meaning ns e.entry.ref = some (eqTerm loadedSort x y))
      (result : meaning ns out = some (eqTerm boolSort (recognized x) (recognized y))) :
      Checked p ns prev out e.entry.context
  | clockLtNotLe (a b : SE)
      (result : meaning ns out = some (eqTerm boolSort (clockCmp "lt" (clockTerm a) (clockTerm b))
        (notTerm (clockCmp "le" (clockTerm b) (clockTerm a))))) : Checked p ns prev out []
  | coClockSign (a b : SE) (result : meaning ns out = some (coClockSignClause a b)) :
      Checked p ns prev out []
  | coClockZeroTriangle (a : SE) (result : meaning ns out = some (coClockZeroTriangleClause a)) :
      Checked p ns prev out []
  | coClockGtNotLe (a : SE) (result : meaning ns out = some (coClockGtNotLeTerm a)) :
      Checked p ns prev out []
  | pnviDifferenceOrder (x y pivot : SE) (result : meaning ns out = some (pnviDifferenceOrderClause x y pivot)) :
      Checked p ns prev out []
  | pnviIndexTriangleLE (x y : SE) (result : meaning ns out = some (pnviIndexTriangleClause x y)) :
      Checked p ns prev out []
  | pnviIndexTriangleGE (x y : SE) (result : meaning ns out = some (pnviIndexTriangleGEClause x y)) :
      Checked p ns prev out []
  | pnviOffsetOrder (x pivot top : SE) (result : meaning ns out = some (pnviOffsetOrderClause x pivot top)) :
      Checked p ns prev out []
  | pnviOffsetTriangleGE (top pivot : SE)
      (result : meaning ns out = some (pnviOffsetTriangleGEClause top pivot)) : Checked p ns prev out []
  | pnviAddressEta (a : SE) (result : meaning ns out = some (pnviAddressEtaTerm a)) : Checked p ns prev out []
  | pnviAddressIndexCtor (i : SE) (result : meaning ns out = some (pnviAddressIndexCtorTerm i)) : Checked p ns prev out []
  | clockLeRefl (a : SE)
      (result : meaning ns out = some (eqTerm boolSort (clockCmp "le" (clockTerm a) (clockTerm a)) trueTerm)) :
      Checked p ns prev out []
  | getIntReduce (z : SE)
      (result : meaning ns out = some (eqTerm intSort z (getIntTerm (specifiedTerm z)))) :
      Checked p ns prev out []
  | getIntCongr (e : Parent prev) (x y : SE)
      (premise : meaning ns e.entry.ref = some (eqTerm loadedSort x y))
      (result : meaning ns out = some (eqTerm intSort (getIntTerm x) (getIntTerm y))) :
      Checked p ns prev out e.entry.context
  | conflict (h e : Parent prev) (x z : SE)
      (negative : meaning ns h.entry.ref = some (notTerm (recognized x)))
      (known : meaning ns e.entry.ref = some (eqTerm loadedSort (ctorTerm z) x))
      (result : meaning ns out = some falseTerm) : Checked p ns prev out (h.entry.context ++ e.entry.context)
  | discharge (e : Parent prev) (x : SE) (localId localRef : Nat)
      (only : e.entry.context = [(localId,localRef)])
      (localTerm : meaning ns localRef = some (notTerm (recognized x)))
      (premise : meaning ns e.entry.ref = some falseTerm)
      (result : meaning ns out = some (recognized x)) : Checked p ns prev out []
  | eventTesterReflect (i : Nat) (x : SE)
      (result : meaning ns out = some (.list [boolSort, .list [.atom "op", .atom "or",
        .list [boolSort,boolSort],boolSort],
        .list [eqTerm eventSort x (eventCtor (toString i)), notTerm (eventTester (toString i) x)]])) :
      Checked p ns prev out []
  | dischargeTwo (e : Parent prev) (n t : Nat × Nat) (x y : SE)
      (locals : e.entry.context.eraseDups = [n,t])
      (negative : meaning ns n.2 = some (notTerm x)) (positive : meaning ns t.2 = some y)
      (premise : meaning ns e.entry.ref = some falseTerm)
      (result : meaning ns out = some (.list [boolSort, .list [.atom "op", .atom "or",
        .list [boolSort,boolSort],boolSort], .list [notTerm y,x]])) : Checked p ns prev out []
  | loadedCoverage (s u : Parent prev) (x : SE)
      (negativeS : meaning ns s.entry.ref = some (notTerm (recognized x)))
      (negativeU : meaning ns u.entry.ref = some (notTerm (recognizedUnspecified x)))
      (result : meaning ns out = some falseTerm) : Checked p ns prev out (s.entry.context ++ u.entry.context)
  | dischargeNegated (e : Parent prev) (x : SE) (localId localRef : Nat)
      (only : e.entry.context.eraseDups = [(localId,localRef)])
      (localTerm : meaning ns localRef = some (notTerm x))
      (premise : meaning ns e.entry.ref = some falseTerm)
      (result : meaning ns out = some x) : Checked p ns prev out []
  | pnviTransThree (a b c : Parent prev) (w x y z : SE)
      (first : meaning ns a.entry.ref = some (eqTerm pnviSort w x))
      (second : meaning ns b.entry.ref = some (eqTerm pnviSort x y))
      (third : meaning ns c.entry.ref = some (eqTerm pnviSort y z))
      (result : meaning ns out = some (eqTerm pnviSort w z)) :
      Checked p ns prev out (a.entry.context ++ b.entry.context ++ c.entry.context)
  | pnviDisjoint (e : Parent prev) (prov addr : SE)
      (premise : meaning ns e.entry.ref = some (eqTerm pnviSort (pnviAllocatedTerm prov addr) pnviNullTerm))
      (result : meaning ns out = some falseTerm) : Checked p ns prev out e.entry.context
  | dischargeNot (e : Parent prev) (x : SE) (localId localRef : Nat)
      (only : e.entry.context = [(localId,localRef)]) (localTerm : meaning ns localRef = some x)
      (premise : meaning ns e.entry.ref = some falseTerm)
      (result : meaning ns out = some (notTerm x)) : Checked p ns prev out []
  | iffTrue (e : Parent prev) (x : SE)
      (premise : meaning ns e.entry.ref = some x)
      (result : meaning ns out = some (eqTerm boolSort x trueTerm)) : Checked p ns prev out e.entry.context
  | rewriteTrue (x : SE) (result : meaning ns out = some (eqTerm boolSort (eqTerm boolSort x trueTerm) x)) :
      Checked p ns prev out []
  | mp (f e : Parent prev) (x y : SE) (fact : meaning ns f.entry.ref = some x)
      (relation : meaning ns e.entry.ref = some (eqTerm boolSort x y)) (result : meaning ns out = some y) :
      Checked p ns prev out (f.entry.context ++ e.entry.context)
  | boolCongr (op : Bool) (xs ys : List SE) (aligned : BoolAlignment ns prev xs ys)
      (result : meaning ns out = some (eqTerm boolSort
        (boolConnective (if op then "and" else "or") xs) (boolConnective (if op then "and" else "or") ys))) :
      Checked p ns prev out (aligned.parents.flatMap fun p => p.entry.context)
  | propositional (split : Bool) (premises : List (QuotedParent ns prev)) (conclusion : Boolean.Reified ns out)
      (checked : (if split then Boolean.checkSplit else Boolean.check)
        (premises.map fun r => r.quoted.quoted.form) conclusion.quoted.form = true) :
      Checked p ns prev out (premises.flatMap QuotedParent.locals)

def Checked.parents {p ns prev out ctx} : Checked p ns prev out ctx → List Nat
  | .core e => e.parents
  | .hyp .. | .rewriteTrue .. | .getIntReduce .. | .eventTesterReflect ..
  | .clockLtNotLe .. | .clockLeRefl .. | .coClockSign ..
  | .coClockZeroTriangle .. | .coClockGtNotLe .. | .pnviDifferenceOrder ..
  | .pnviIndexTriangleLE .. | .pnviIndexTriangleGE .. | .pnviOffsetOrder ..
  | .pnviOffsetTriangleGE .. | .pnviAddressEta .. | .pnviAddressIndexCtor .. => []
  | .getIntCongr e .. | .congr e .. | .discharge e .. | .iffTrue e ..
  | .pnviDisjoint e .. | .dischargeNot e .. | .dischargeNegated e .. | .dischargeTwo e .. => [e.ordinal]
  | .pnviTransThree a b c .. => [a.ordinal,b.ordinal,c.ordinal]
  | .conflict e f .. | .mp e f .. | .loadedCoverage e f .. => [e.ordinal,f.ordinal]
  | .propositional _ ps .. => ps.map fun e => e.parent.ordinal
  | .boolCongr _ _ _ a _ => a.parents.map (·.ordinal)

def Checked.directSources {p ns prev out ctx} : Checked p ns prev out ctx → List Asserted.Source
  | .core e => e.sources
  | _ => []

/-- Local discharge changes only the local context; every checked parent,
including a discharged conflict, contributes its asserted support. -/
def Checked.dependencies {p ns prev out ctx} (e : Checked p ns prev out ctx) : List Asserted.Source :=
  (e.directSources ++ (prev.filter fun row => e.parents.contains row.1).flatMap
    (fun row => row.2.sources)).eraseDups

def certify (p : LinkedPacket) (a : Asserted.Projection) (ns : Array Node) (prev : Table)
    (r : Row) : Option ((ctx : Context) × Checked p ns prev r.conclusion ctx) := do
  let out := r.conclusion
  guard (r.ordinal > 0 && r.ordinal < a.proofNodes && (prev.lookup r.ordinal).isNone)
  match r.rule with
  | .boolHypothesis =>
      let _ ← meaning ns out
      return ⟨_, .hyp r.ordinal⟩
  | .eventTesterReflect i x c t e n => do
      guard (i < 6 && eventSchema ∈ p.packet.datatypes)
      let operand ← p.nodes[x]?
      let ctor ← p.nodes[c]?
      let tester ← ns[t]?
      let equality ← ns[e]?
      let negative ← ns[n]?
      let result ← ns[out]?
      guard (operand.ty == eventSort && ctor.expanded == eventCtor (toString i) &&
        tester.kids == [x] && equality.kids == [x,c] && negative.kids == [t] && result.kids == [e,n])
      let term := SE.list [boolSort, .list [.atom "op", .atom "or", .list [boolSort,boolSort],boolSort],
        .list [eqTerm eventSort operand.expanded (eventCtor (toString i)),
          notTerm (eventTester (toString i) operand.expanded)]]
      if h : meaning ns out = some term then return ⟨[], .eventTesterReflect i operand.expanded h⟩
      else none
  | .dischargeTwo i neg pos => do
      let e ← parent prev i
      let n ← parent prev neg
      let t ← parent prev pos
      let no ← ns[n.entry.ref]?
      let [k] := no.kids | none
      let x ← meaning ns k
      let y ← meaning ns t.entry.ref
      let term := SE.list [boolSort, .list [.atom "op", .atom "or", .list [boolSort,boolSort],boolSort],
        .list [notTerm y,x]]
      if h : e.entry.context.eraseDups = [(neg,n.entry.ref),(pos,t.entry.ref)] ∧
          meaning ns n.entry.ref = some (notTerm x) ∧ meaning ns t.entry.ref = some y ∧
          meaning ns e.entry.ref = some falseTerm ∧ meaning ns out = some term then
        return ⟨[], .dischargeTwo e _ _ x y h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
      else none
  | .loadedCoverage i j => do
      let s ← parent prev i
      let u ← parent prev j
      let sn ← ns[s.entry.ref]?
      let un ← ns[u.entry.ref]?
      let [si] := sn.kids | none
      let [ui] := un.kids | none
      let sp ← recognizer ns si
      let up ← ns[ui]?
      guard (up.key == unspecifiedRecognizer && up.ty == boolSort && up.kids == [sp.operandRef])
      if h : meaning ns s.entry.ref = some (notTerm (recognized sp.operand)) ∧
          meaning ns u.entry.ref = some (notTerm (recognizedUnspecified sp.operand)) ∧
          meaning ns out = some falseTerm then
        some ⟨_, .loadedCoverage s u sp.operand h.1 h.2.1 h.2.2⟩
      else none
  | .dischargeNegated i => do
      let e ← parent prev i
      let [(n,ref)] := e.entry.context.eraseDups | none
      let neg ← ns[ref]?
      guard (neg.kids == [out])
      let x ← meaning ns out
      if h : e.entry.context.eraseDups = [(n,ref)] ∧ meaning ns ref = some (notTerm x) ∧
          meaning ns e.entry.ref = some falseTerm ∧ meaning ns out = some x then
        some ⟨[], .dischargeNegated e x n ref h.1 h.2.1 h.2.2.1 h.2.2.2⟩
      else none
  | .pnviHypothesis => do
      let q ← equality ns r.conclusion
      guard (q.sort == pnviSort && q.left == pnviNullTerm)
      return ⟨_, .hyp r.ordinal⟩
  | .pnviTransThree i j k => do
      let a ← parent prev i
      let b ← parent prev j
      let c ← parent prev k
      let w ← equality ns a.entry.ref
      let x ← equality ns b.entry.ref
      let y ← equality ns c.entry.ref
      let z ← equality ns r.conclusion
      guard (w.rightRef == x.leftRef && x.rightRef == y.leftRef &&
        w.leftRef == z.leftRef && y.rightRef == z.rightRef)
      if h : meaning ns a.entry.ref = some (eqTerm pnviSort w.left w.right) ∧
          meaning ns b.entry.ref = some (eqTerm pnviSort w.right x.right) ∧
          meaning ns c.entry.ref = some (eqTerm pnviSort x.right y.right) ∧
          meaning ns r.conclusion = some (eqTerm pnviSort w.left y.right) then
        some ⟨_, .pnviTransThree a b c w.left w.right x.right y.right h.1 h.2.1 h.2.2.1 h.2.2.2⟩
      else none
  | .pnviDisjoint i => do
      guard (p.packet.datatypes.contains pnviSchema && p.packet.datatypes.contains pnviAddrSchema)
      let e ← parent prev i
      let q ← equality ns e.entry.ref
      let ctor ← ns[q.leftRef]?
      let [pRef,aRef] := ctor.kids | none
      let prov ← ns[pRef]?
      let addr ← ns[aRef]?
      guard (ctor.key == pnviAllocated && prov.ty == intSort && addr.ty == pnviAddrSort)
      if h : meaning ns e.entry.ref = some (eqTerm pnviSort (pnviAllocatedTerm prov.expanded addr.expanded)
          pnviNullTerm) ∧ meaning ns r.conclusion = some falseTerm then
        some ⟨_, .pnviDisjoint e prov.expanded addr.expanded h.1 h.2⟩
      else none
  | .dischargeNot i => do
      let e ← parent prev i
      let [(n,ref)] := e.entry.context | none
      let x ← meaning ns ref
      let out ← ns[r.conclusion]?
      guard (out.kids == [ref])
      if h : e.entry.context = [(n,ref)] ∧ meaning ns ref = some x ∧
          meaning ns e.entry.ref = some falseTerm ∧ meaning ns r.conclusion = some (notTerm x) then
        some ⟨[], .dischargeNot e x n ref h.1 h.2.1 h.2.2.1 h.2.2.2⟩
      else none
  | .clockLtNotLe => do
      let eqn ← ns[out]?
      let [l,n] := eqn.kids | none
      let lt ← ns[l]?
      let [x,y] := lt.kids | none
      let neg ← ns[n]?
      let [k] := neg.kids | none
      let le ← ns[k]?
      let p0 ← p.nodes[x]?
      let p1 ← p.nodes[y]?
      let a ← clockOperand p0.expanded
      let b ← clockOperand p1.expanded
      guard (le.kids == [y,x])
      if h : meaning ns out = some (eqTerm boolSort (clockCmp "lt" (clockTerm a) (clockTerm b))
          (notTerm (clockCmp "le" (clockTerm b) (clockTerm a)))) then
        return ⟨[], .clockLtNotLe a b h⟩
      else none
  | .coClockSign x y => do
      let l ← p.nodes[x]?
      let v ← p.nodes[y]?
      let a ← coClockOperand l.expanded
      let b ← coClockOperand v.expanded
      if h : meaning ns r.conclusion = some (coClockSignClause a b) then
        return ⟨[], .coClockSign a b h⟩
      else none
  | .coClockZeroTriangle x => do
      let l ← p.nodes[x]?
      let a ← coClockOperand l.expanded
      if h : meaning ns r.conclusion = some (coClockZeroTriangleClause a) then
        return ⟨[], .coClockZeroTriangle a h⟩
      else none
  | .coClockGtNotLe x => do
      let l ← p.nodes[x]?
      let a ← coClockOperand l.expanded
      if h : meaning ns r.conclusion = some (coClockGtNotLeTerm a) then
        return ⟨[], .coClockGtNotLe a h⟩
      else none
  | .pnviDifferenceOrder i j k => do
      let x ← pnviIndexOperand (← ns[i]?).expanded
      let y ← pnviIndexOperand (← ns[j]?).expanded
      let pivot ← pnviIndexOperand (← ns[k]?).expanded
      if h : meaning ns r.conclusion = some (pnviDifferenceOrderClause x y pivot) then
        return ⟨[], .pnviDifferenceOrder x y pivot h⟩
      else none
  | .pnviIndexTriangleLE i j => do
      let x ← pnviIndexOperand (← ns[i]?).expanded
      let y ← pnviIndexOperand (← ns[j]?).expanded
      if h : meaning ns r.conclusion = some (pnviIndexTriangleClause x y) then
        return ⟨[], .pnviIndexTriangleLE x y h⟩
      else none
  | .pnviIndexTriangleGE i j => do
      let x ← pnviIndexOperand (← ns[i]?).expanded
      let y ← pnviIndexOperand (← ns[j]?).expanded
      if h : meaning ns r.conclusion = some (pnviIndexTriangleGEClause x y) then
        return ⟨[], .pnviIndexTriangleGE x y h⟩
      else none
  | .pnviOffsetOrder i j k => do
      let x ← pnviIndexOperand (← ns[i]?).expanded
      let pivot ← pnviIndexOperand (← ns[j]?).expanded
      let top ← pnviIndexOperand (← ns[k]?).expanded
      if h : meaning ns r.conclusion = some (pnviOffsetOrderClause x pivot top) then
        return ⟨[], .pnviOffsetOrder x pivot top h⟩
      else none
  | .pnviOffsetTriangleGE i j => do
      let top ← pnviIndexOperand (← ns[i]?).expanded
      let pivot ← pnviIndexOperand (← ns[j]?).expanded
      if h : meaning ns r.conclusion = some (pnviOffsetTriangleGEClause top pivot) then
        return ⟨[], .pnviOffsetTriangleGE top pivot h⟩
      else none
  | .pnviAddressEta i => do
      let n ← ns[i]?
      guard (n.ty == pnviAddrSort && p.packet.datatypes.contains pnviAddrSchema)
      if h : meaning ns r.conclusion = some (pnviAddressEtaTerm n.expanded) then
        return ⟨[], .pnviAddressEta n.expanded h⟩
      else none
  | .pnviAddressIndexCtor i => do
      let n ← ns[i]?
      guard (n.ty == intSort && p.packet.datatypes.contains pnviAddrSchema)
      if h : meaning ns r.conclusion = some (pnviAddressIndexCtorTerm n.expanded) then
        return ⟨[], .pnviAddressIndexCtor n.expanded h⟩
      else none
  | .clockLeRefl => do
      let eqn ← ns[out]?
      let [l,_] := eqn.kids | none
      let le ← ns[l]?
      let [x,y] := le.kids | none
      guard (x == y)
      let operand ← p.nodes[x]?
      let a ← clockOperand operand.expanded
      if h : meaning ns out = some (eqTerm boolSort (clockCmp "le" (clockTerm a) (clockTerm a)) trueTerm) then
        return ⟨[], .clockLeRefl a h⟩
      else none
  | .getIntReduce => do
      let q ← equality ns r.conclusion
      let x ← getIntOperand ns q.rightRef
      let a ← ns[x]?
      guard (a.key == specifiedCtor && a.kids == [q.leftRef])
      if h : meaning ns r.conclusion = some (eqTerm intSort q.left (getIntTerm (specifiedTerm q.left))) then
        some ⟨[], .getIntReduce q.left h⟩
      else none
  | .getIntCongr n => do
      let e ← parent prev n
      let q ← equality ns e.entry.ref
      let out ← equality ns r.conclusion
      guard ((← getIntOperand ns out.leftRef) == q.leftRef &&
        (← getIntOperand ns out.rightRef) == q.rightRef)
      if h : meaning ns e.entry.ref = some (eqTerm loadedSort q.left q.right) ∧
          meaning ns r.conclusion = some (eqTerm intSort (getIntTerm q.left) (getIntTerm q.right)) then
        some ⟨e.entry.context, .getIntCongr e q.left q.right h.1 h.2⟩
      else none
  | .core rule =>
      let ctx ← coreContext prev rule
      let ev ← Replay.certify p a ns (available ctx prev) ⟨r.ordinal,out,rule⟩
      return ⟨ctx,.core ev⟩
  | .hypothesis =>
      let n ← ns[out]?
      let [i] := n.kids | none
      let x ← recognizer ns i
      guard (decide (meaning ns out = some (notTerm (recognized x.operand))))
      return ⟨_, .hyp r.ordinal⟩
  | .recognizerCongr ord =>
      let e ← parent prev ord
      let eq ← equality ns e.entry.ref
      let res ← equality ns out
      let l ← recognizer ns res.leftRef
      let r ← recognizer ns res.rightRef
      guard (l.operandRef == eq.leftRef && r.operandRef == eq.rightRef)
      if h : meaning ns e.entry.ref = some (eqTerm loadedSort l.operand r.operand) ∧
             meaning ns out = some (eqTerm boolSort (recognized l.operand) (recognized r.operand)) then
        return ⟨_, .congr e l.operand r.operand h.1 h.2⟩
      else none
  | .specifiedConflict hyp known =>
      let h ← parent prev hyp
      let e ← parent prev known
      guard (decide (h.entry.context = [(hyp,h.entry.ref)] ∧ e.entry.context = []))
      let n ← ns[h.entry.ref]?
      let [test] := n.kids | none
      let x ← recognizer ns test
      let eq ← equality ns e.entry.ref
      guard (eq.rightRef == x.operandRef)
      let k ← ns[eq.leftRef]?
      let [z] := k.kids | none
      let arg ← ns[z]?
      guard (decide (k.key = specifiedCtor ∧ k.ty = loadedSort ∧ arg.ty = intSort))
      if ev : meaning ns h.entry.ref = some (notTerm (recognized x.operand)) ∧
          meaning ns e.entry.ref = some (eqTerm loadedSort (ctorTerm arg.expanded) x.operand) ∧
          meaning ns out = some falseTerm then
        return ⟨_, .conflict h e x.operand arg.expanded ev.1 ev.2.1 ev.2.2⟩
      else none
  | .dischargeOne ord =>
      let e ← parent prev ord
      let [(hyp,ref)] := e.entry.context | none
      let nr ← ns[ref]?
      let [child] := nr.kids | none
      guard (child == out)
      let x ← recognizer ns out
      if h : e.entry.context = [(hyp,ref)] ∧ meaning ns ref = some (notTerm (recognized x.operand)) ∧
          meaning ns e.entry.ref = some falseTerm then
        return ⟨[], .discharge e x.operand hyp ref h.1 h.2.1 h.2.2 x.represented⟩
      else none
  | .iffTrue ord =>
      let e ← parent prev ord
      let eq ← equality ns out
      guard (eq.leftRef == e.entry.ref)
      if h : meaning ns e.entry.ref = some eq.left ∧ meaning ns out = some (eqTerm boolSort eq.left trueTerm) then
        return ⟨_, .iffTrue e eq.left h.1 h.2⟩
      else none
  | .rewriteEqTrue =>
      let eq ← equality ns out
      let inner ← equality ns eq.leftRef
      guard (inner.leftRef == eq.rightRef)
      if h : meaning ns out = some (eqTerm boolSort (eqTerm boolSort eq.right trueTerm) eq.right) then
        return ⟨[], .rewriteTrue eq.right h⟩
      else none
  | .mp fact relation =>
      let f ← parent prev fact
      let e ← parent prev relation
      let eq ← equality ns e.entry.ref
      guard (eq.leftRef == f.entry.ref && eq.rightRef == out)
      if h : meaning ns f.entry.ref = some eq.left ∧
          meaning ns e.entry.ref = some (eqTerm boolSort eq.left eq.right) ∧ meaning ns out = some eq.right then
        return ⟨_, .mp f e eq.left eq.right h.1 h.2.1 h.2.2⟩
      else none
  | .boolCongr positions => do
      let result ← ns[out]?
      let [left,right] := result.kids | none
      let l ← ns[left]?
      let r ← ns[right]?
      let op ← if l.key == boolConnectiveHead "and" && r.key == l.key then some true
        else if l.key == boolConnectiveHead "or" && r.key == l.key then some false else none
      let ⟨xs,ys,aligned⟩ ← align ns prev l.kids r.kids positions
      let head := if op then "and" else "or"
      if h : meaning ns out = some (eqTerm boolSort (boolConnective head xs) (boolConnective head ys)) then
        return ⟨_, .boolCongr op xs ys aligned h⟩
      else none
  | .propositional premises | .splitProp premises =>
      let split := match r.rule with | .splitProp _ => true | _ => false
      let ps : List (QuotedParent ns prev) ← premises.mapM fun i => do
        let e ← parent prev i
        return ⟨e, ← Boolean.reify ns e.entry.ref⟩
      let q ← Boolean.reify ns out
      if h : (if split then Boolean.checkSplit else Boolean.check)
          (ps.map fun r => r.quoted.quoted.form) q.quoted.form = true then
        return ⟨_, .propositional split ps q h⟩
      else none

def run (p : LinkedPacket) (a : Asserted.Projection) (ns : Array Node) (prev : Table) :
    List Row → Option Table
  | [] => some prev
  | r :: rs => match certify p a ns prev r with
    | some ⟨ctx,e⟩ => run p a ns ((r.ordinal,⟨r.conclusion,ctx,e.dependencies⟩) :: prev) rs
    | none => none

structure Result where
  packet : LinkedPacket
  terms : Array Node
  table : Table
  goal : Nat
  ref : Nat
  sources : List Asserted.Source
  closedGoal : table.lookup goal = some ⟨ref,[],sources⟩

def selectGoal (p : LinkedPacket) (ns : Array Node) (t : Table) (g : Nat) : Option Result := do
  let e ← t.lookup g
  if h : t.lookup g = some ⟨e.ref,[],e.sources⟩ then return ⟨p,ns,t,g,e.ref,e.sources,h⟩ else none

/-- The ordinal is interpreted only with the captured `Loaded_Int` schema.
The two accessor names coincide, so their spelling alone is not a role check. -/
def loadedSchema : SE := .list [loadedKey,
  .list [.atom "x7370656369666965645f496e74", .list [.atom "x6765745f496e74", intSort]],
  .list [.atom "x756e7370656369666965645f496e74",
    .list [.atom "x6765745f496e74", .list [.atom "dt", .atom "x4374797065"]]]]

def validate (dag asserted table : ByteArray) : Option Result := do
  let p ← decodeLinked true dag
  let a ← Asserted.decode asserted
  if Asserted.check p a && p.packet.datatypes.contains loadedSchema then
    let (ns, rows, goal) ← decode p table
    let t ← run p a ns [] rows
    selectGoal p ns t goal
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped
