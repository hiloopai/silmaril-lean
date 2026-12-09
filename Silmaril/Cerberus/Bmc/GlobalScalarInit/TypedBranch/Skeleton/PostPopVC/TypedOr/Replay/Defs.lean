module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Defs

/-! Dependency-ordered replay of asserted inputs, conjunction elimination,
symmetry, and oriented two-parent equality transitivity. No other proof rule
or local hypothesis is a premise. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay

open Silmaril.Logic.Smt
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics (Loaded CType)

def loadedKey : SE := .atom "x4c6f616465645f496e74"
def loadedSort : SE := .list [.atom "dt", loadedKey]
def specifiedCtor : SE := .list [.atom "ctor", loadedKey, .atom "0"]
def specifiedRecognizer : SE := .list [.atom "is", loadedKey, .atom "0"]
def recognized (x : SE) : SE := .list [boolSort, specifiedRecognizer, .list [x]]
def unspecifiedRecognizer : SE := .list [.atom "is",loadedKey,.atom "1"]
def recognizedUnspecified (x : SE) : SE := .list [boolSort, unspecifiedRecognizer, .list [x]]
def specifiedTerm (x : SE) : SE := .list [loadedSort, specifiedCtor, .list [x]]
def getIntKey : SE := .list [.atom "access", loadedKey, .atom "0", .atom "0"]
def getIntTerm (x : SE) : SE := .list [intSort, getIntKey, .list [x]]

def pnviKey : SE := .atom "x5074725f504e5649"
def pnviAddrKey : SE := .atom "x416464725f504e5649"
def pnviSort : SE := .list [.atom "dt",pnviKey]
def pnviAddrSort : SE := .list [.atom "dt",pnviAddrKey]
def pnviAllocated : SE := .list [.atom "ctor",pnviKey,.atom "0"]
def pnviNull : SE := .list [.atom "ctor",pnviKey,.atom "1"]
def pnviNullTerm : SE := .list [pnviSort,pnviNull,.list []]
def pnviAllocatedTerm (p a : SE) : SE := .list [pnviSort,pnviAllocated,.list [p,a]]
def pnviAddrCtor : SE := .list [.atom "ctor",pnviAddrKey,.atom "0"]

def pnviSchema : SE := .list [pnviKey,
  .list [.atom "x7074725f706e7669", .list [.atom "x6765745f70726f76",intSort],
    .list [.atom "x6765745f61646472",pnviAddrSort]],
  .list [.atom "x6e756c6c5f706e7669"],.list [.atom "x666e5f706e7669"]]

def pnviAddrSchema : SE := .list [pnviAddrKey,
  .list [.atom "x616464725f706e7669", .list [.atom "x6765745f696e6465785f706e7669",intSort]]]

def eventKey : SE := .atom "x4576656e74"
def eventSort : SE := .list [.atom "dt", eventKey]
def eventSchema : SE := .list [eventKey,
  .list [.atom "x23455f30"], .list [.atom "x23455f31"], .list [.atom "x23455f32"],
  .list [.atom "x23455f33"], .list [.atom "x23455f34"], .list [.atom "x23455f35"]]
def eventCtor (i : String) : SE := .list [eventSort, .list [.atom "ctor", eventKey, .atom i], .list []]
def eventTester (i : String) (x : SE) : SE :=
  .list [boolSort, .list [.atom "is", eventKey, .atom i], .list [x]]
def eventGuardKey : SE := .list [.atom "uf", .atom "x677561726421313632", .list [eventSort], boolSort]
def eventGuardTerm (x : SE) : SE := .list [boolSort,eventGuardKey,.list [x]]
def clockKey : SE := .list [.atom "uf", .atom "x73625f726621313834", .list [eventSort], intSort]
def clockTerm (x : SE) : SE := .list [intSort,clockKey,.list [x]]
/-- Recognize only the actual `sb_rf : Event → Int` head and profile.
Other comparisons keep their pre-existing interpretation. -/
def clockOperand : SE → Option SE
  | .list [.atom "int", .list [.atom "uf", .atom "x73625f726621313834",
      .list [.list [.atom "dt", .atom "x4576656e74"]], .atom "int"], .list [x]] => some x
  | _ => none

def clockCmpKey (op : String) : SE := .list [.atom "op", .atom op, .list [intSort,intSort],boolSort]
def clockCmp (op : String) (x y : SE) : SE := .list [boolSort,clockCmpKey op,.list [x,y]]

def coClockKey : SE := .list [.atom "uf", .atom "x636f5f636c6b21313533", .list [eventSort], intSort]
def coClockTerm (e : SE) : SE := .list [intSort,coClockKey,.list [e]]
def intLitTerm (z : String) : SE := .list [intSort,.list [.atom "int-lit",.atom z],.list []]
def intBinKey (op : String) : SE := .list [.atom "op",.atom op,.list [intSort,intSort],intSort]
def intBinTerm (op : String) (x y : SE) : SE := .list [intSort,intBinKey op,.list [x,y]]

/-- Native normalized syntax for `coClock(a) - coClock(b) ≤ 0`. -/
def coClockDiffLE (a b : SE) : SE := clockCmp "le"
  (intBinTerm "add" (coClockTerm a) (intBinTerm "mul" (intLitTerm "-1") (coClockTerm b)))
  (intLitTerm "0")

def coClockOperand : SE → Option SE
  | .list [ty,k,.list [e]] => if ty == intSort && k == coClockKey then some e else none
  | _ => none

def coClockNegOperand : SE → Option SE
  | .list [ty,k,.list [literal,x]] => do
      guard (ty == intSort && k == intBinKey "mul" && literal == intLitTerm "-1")
      coClockOperand x
  | _ => none

/-- The observed linear form is `(+ a (* (-1) b))`, not an unordered
pair of clocks. Return the Event operands in minuend/subtrahend order. -/
def coClockDiffOperands : SE → Option (SE × SE)
  | .list [ty,k,.list [x,y]] => do
      guard (ty == intSort && k == intBinKey "add")
      return (← coClockOperand x, ← coClockNegOperand y)
  | _ => none

def pnviGetAddrKey : SE := .list [.atom "access",pnviKey,.atom "0",.atom "1"]
def pnviGetAddrTerm (p : SE) : SE := .list [pnviAddrSort,pnviGetAddrKey,.list [p]]

def pnviIndexKey : SE := .list [.atom "access",pnviAddrKey,.atom "0",.atom "0"]
def pnviAddrTerm (i : SE) : SE := .list [pnviAddrSort,pnviAddrCtor,.list [i]]
def pnviIndexTerm (a : SE) : SE := .list [intSort,pnviIndexKey,.list [a]]
def pnviIndexLE (a b : SE) : SE := clockCmp "le" (pnviIndexTerm a) (pnviIndexTerm b)
def pnviIndexBound (op : String) (a b : SE) : SE := clockCmp op
  (intBinTerm "add" (pnviIndexTerm a) (intBinTerm "mul" (intLitTerm "-1") (pnviIndexTerm b)))
  (intLitTerm "0")

def pnviIndexOperand : SE → Option SE
  | .list [ty,k,.list [a]] => if ty == intSort && k == pnviIndexKey then some a else none
  | _ => none

def pnviIndexNegOperand : SE → Option SE
  | .list [ty,k,.list [z,x]] => do
      guard (ty == intSort && k == intBinKey "mul" && z == intLitTerm "-1")
      pnviIndexOperand x
  | _ => none

def pnviIndexDiffOperands : SE → Option (SE × SE)
  | .list [ty,k,.list [x,y]] => do
      guard (ty == intSort && k == intBinKey "add")
      return (← pnviIndexOperand x, ← pnviIndexNegOperand y)
  | _ => none

def pnviIndexOffset (a : SE) : SE := intBinTerm "add" (intLitTerm "3") (pnviIndexTerm a)
def pnviIndexOffsetGE (top a : SE) : SE := clockCmp "ge"
  (intBinTerm "add" (pnviIndexTerm top) (intBinTerm "mul" (intLitTerm "-1") (pnviIndexOffset a)))
  (intLitTerm "0")

def pnviOffsetOperand : SE → Option SE
  | .list [ty,k,.list [z,x]] => do
      guard (ty == intSort && k == intBinKey "add" && z == intLitTerm "3")
      pnviIndexOperand x
  | _ => none

def pnviOffsetNegOperand : SE → Option SE
  | .list [ty,k,.list [z,x]] => do
      guard (ty == intSort && k == intBinKey "mul" && z == intLitTerm "-1")
      pnviOffsetOperand x
  | _ => none

def pnviOffsetDiffOperands : SE → Option (SE × SE)
  | .list [ty,k,.list [x,y]] => do
      guard (ty == intSort && k == intBinKey "add")
      return (← pnviIndexOperand x, ← pnviOffsetNegOperand y)
  | _ => none

structure Model where
  carrier : SE → Type
  denote : (s : SE) → SE → carrier s
  atom : SE → Prop
  loaded : SE → Loaded
  integer : SE → Int
  getUnspecifiedInt : CType → Int
  pnvi : SE → Body1.Pointer Int := fun _ => .null
  pnviAddress : SE → Int := fun _ => 0
  pnviNullAddress : Int := 0
  pnviFnAddress : Int := 0
  event : SE → Nat := fun _ => 0
  rfInv : Nat → Nat := fun _ => 0
  eventGuard : Nat → Prop := fun _ => False
  sbRfClock : Nat → Int := fun _ => 0
  coClock : Nat → Int := fun _ => 0

/-- One value per event term. Constructor and tester ordinals share the
same interpretation, and the exact RF inverse is a function on that carrier. -/
def eventDenote (m : Model) : SE → Nat
  | t@(.list [.list [.atom "dt", .atom "x4576656e74"],
      .list [.atom "ctor", .atom "x4576656e74", .atom i], .list []]) => i.toNat?.getD (m.event t)
  | .list [.list [.atom "dt", .atom "x4576656e74"],
      .list [.atom "uf", .atom "x72665f696e7621313535", .list [.list [.atom "dt", .atom "x4576656e74"]],
        .list [.atom "dt", .atom "x4576656e74"]], .list [x]] => m.rfInv (eventDenote m x)
  | t => m.event t

mutual

/-- The exact `Loaded_Int` accessor is total, sharing the same loaded operand
denotation as recognizers and equality. The off-constructor function is fixed
by the model, not supplied independently at each reference. -/
def intDenote (m : Model) : SE → Int
  | t@(.list [.atom "int", .list [.atom "int-lit", .atom z], .list []]) => z.toInt?.getD (m.integer t)
  | t@(.list [ty,key,.list [x]]) =>
      if ty = intSort ∧ key = getIntKey then (loadedDenote m x).field m.getUnspecifiedInt
      else if ty = intSort ∧ key = clockKey then m.sbRfClock (eventDenote m x)
      else if ty = intSort ∧ key = coClockKey then m.coClock (eventDenote m x)
      else if ty = intSort ∧ key = pnviIndexKey then pnviAddrDenote m x
      else m.integer t
  | t@(.list [.atom "int", .list [.atom "op", _, _, _], .list [x,y]]) => match coClockDiffOperands t with
    | some (a,b) => m.coClock (eventDenote m a) - m.coClock (eventDenote m b)
    | none => match coClockNegOperand t with
      | some e => -(m.coClock (eventDenote m e))
      | none => if (pnviIndexDiffOperands t).isSome then intDenote m x + intDenote m y
        else if (pnviIndexNegOperand t).isSome then -intDenote m y
        else if (pnviOffsetDiffOperands t).isSome then intDenote m x + intDenote m y
        else if (pnviOffsetNegOperand t).isSome then -intDenote m y
        else if (pnviOffsetOperand t).isSome then 3 + intDenote m y
        else m.integer t
  | t => m.integer t

def loadedDenote (m : Model) : SE → Loaded
  | t@(.list [ty, k, .list [x]]) =>
      if ty = loadedSort ∧ k = specifiedCtor then .specified (intDenote m x) else m.loaded t
  | t => m.loaded t

def pnviAddrDenote (m : Model) : SE → Int
  | t@(.list [s,k,.list [x]]) =>
    if s = pnviAddrSort ∧ k = pnviAddrCtor then intDenote m x
    else if s = pnviAddrSort ∧ k = pnviGetAddrKey then
      match pnviDenote m x with
      | .allocated _ address => address
      | .null => m.pnviNullAddress
      | .fn => m.pnviFnAddress
    else m.pnviAddress t
  | t => m.pnviAddress t

def pnviDenote (m : Model) : SE → Body1.Pointer Int
  | t@(.list [s,k,.list [p,a]]) =>
    if s = pnviSort ∧ k = pnviAllocated then .allocated (intDenote m p) (pnviAddrDenote m a) else m.pnvi t
  | t@(.list [s,k,.list []]) =>
    if s = pnviSort ∧ k = pnviNull then .null
    else if s = pnviSort ∧ k = .list [.atom "ctor",pnviKey,.atom "2"] then .fn
    else m.pnvi t
  | t => m.pnvi t

end

def equalObjects (m : Model) (s x y : SE) : Prop :=
  if s = loadedSort then loadedDenote m x = loadedDenote m y
  else if s = intSort then intDenote m x = intDenote m y
  else if s = pnviSort then pnviDenote m x = pnviDenote m y
  else if s = pnviAddrSort then pnviAddrDenote m x = pnviAddrDenote m y
  else if s = eventSort then eventDenote m x = eventDenote m y
  else m.denote s x = m.denote s y

mutual

/-- Boolean connectives and equality share one interpretation. Non-Boolean
operands are interpreted by sort and complete term, not by equality node. -/
def eval (m : Model) : SE → Prop
  | .list [.atom "bool", .list [.atom "op", .atom "true", .list [], .atom "bool"], .list []] => True
  | .list [.atom "bool", .list [.atom "op", .atom "false", .list [], .atom "bool"], .list []] => False
  | .list [.atom "bool", .list [.atom "op", .atom "and", .list [.atom "bool", .atom "bool"], .atom "bool"],
      .list xs] => evalAll m xs
  | .list [.atom "bool", .list [.atom "op", .atom "or", .list [.atom "bool", .atom "bool"], .atom "bool"],
      .list xs] => evalAny m xs
  | .list [.atom "bool", .list [.atom "op", .atom "not", .list [.atom "bool"], .atom "bool"],
      .list [x]] => ¬ eval m x
  | .list [.atom "bool", .list [.atom "op", .atom "implies", .list [.atom "bool", .atom "bool"], .atom "bool"],
      .list [x,y]] => eval m x → eval m y
  | .list [.atom "bool", .list [.atom "is", .atom "x4c6f616465645f496e74", .atom "0"], .list [x]] =>
      (loadedDenote m x).isSpecified = true
  | .list [.atom "bool", .list [.atom "is", .atom "x4c6f616465645f496e74", .atom "1"], .list [x]] =>
      (loadedDenote m x).isSpecified = false
  | .list [.atom "bool", .list [.atom "is", .atom "x4576656e74", .atom i], .list [x]] =>
      ∃ n, i.toNat? = some n ∧ eventDenote m x = n
  | t@(.list [.atom "bool", .list [.atom "uf", _, .list [], .atom "bool"], .list []]) => m.atom t
  | .list [.atom "bool", .list [.atom "uf", .atom "x677561726421313632",
      .list [.list [.atom "dt", .atom "x4576656e74"]], .atom "bool"], .list [x]] =>
      m.eventGuard (eventDenote m x)
  | t@(.list [.atom "bool", .list [.atom "op", .atom "lt", .list [.atom "int",.atom "int"], .atom "bool"], .list [x,y]]) =>
      match clockOperand x, clockOperand y with
      | some a, some b => m.sbRfClock (eventDenote m a) < m.sbRfClock (eventDenote m b)
      | _, _ => match coClockOperand x, coClockOperand y with
        | some a, some b => m.coClock (eventDenote m a) < m.coClock (eventDenote m b)
        | _, _ => m.atom t
  | t@(.list [.atom "bool", .list [.atom "op", .atom "le", .list [.atom "int",.atom "int"], .atom "bool"], .list [x,y]]) =>
      match clockOperand x, clockOperand y with
      | some a, some b => m.sbRfClock (eventDenote m a) ≤ m.sbRfClock (eventDenote m b)
      | _, _ => if y == intLitTerm "0" && (coClockDiffOperands x).isSome then
          intDenote m x ≤ 0
        else if (pnviIndexOperand x).isSome && (pnviIndexOperand y).isSome then intDenote m x ≤ intDenote m y
        else if y == intLitTerm "0" && (pnviIndexDiffOperands x).isSome then intDenote m x ≤ 0
        else if y == intLitTerm "0" then
          match coClockOperand x with
          | some a => m.coClock (eventDenote m a) ≤ 0
          | none => m.atom t
        else m.atom t
  | t@(.list [.atom "bool", .list [.atom "op", .atom "ge", .list [.atom "int",.atom "int"], .atom "bool"], .list [x,y]]) =>
      if y == intLitTerm "0" && ((pnviIndexDiffOperands x).isSome || (pnviOffsetDiffOperands x).isSome) then
        0 ≤ intDenote m x else m.atom t
  | t@(.list [.atom "bool", .list [.atom "op", .atom "gt", .list [.atom "int",.atom "int"], .atom "bool"], .list [x,y]]) =>
      if y == intLitTerm "0" then
        match coClockOperand x with
        | some a => 0 < m.coClock (eventDenote m a)
        | none => m.atom t
      else m.atom t
  | .list [.atom "bool", .list [.atom "op", .atom "eq", .list [s,_], .atom "bool"], .list [x,y]] =>
      if s = boolSort then (eval m x ↔ eval m y) else equalObjects m s x y
  | t => m.atom t

def evalAll (m : Model) : List SE → Prop
  | [] => True
  | x :: xs => eval m x ∧ evalAll m xs

def evalAny (m : Model) : List SE → Prop
  | [] => False
  | x :: xs => eval m x ∨ evalAny m xs

end

def eqKey (s : SE) : SE := .list [.atom "op", .atom "eq", .list [s,s], boolSort]
def eqTerm (s l r : SE) : SE := .list [boolSort, eqKey s, .list [l,r]]
def andTerm (xs : List SE) : SE :=
  .list [boolSort, .list [.atom "op", .atom "and", .list [boolSort,boolSort], boolSort], .list xs]

def meaning (ns : Array Node) (ref : Nat) : Option SE := do
  let n ← ns[ref]?
  guard (decide (n.ty = boolSort))
  return n.expanded

def Holds (ns : Array Node) (m : Model) (ref : Nat) : Prop :=
  ∃ t, meaning ns ref = some t ∧ eval m t

abbrev Entries := List (Nat × Nat)

def InputsHold (p : LinkedPacket) (m : Model) : Prop :=
  ∀ s k t, Asserted.sourceRef p s = some k → meaning p.nodes k = some t → eval m t

def InputsOn (p : LinkedPacket) (m : Model) (sources : List Asserted.Source) : Prop :=
  ∀ s ∈ sources, ∀ k t, Asserted.sourceRef p s = some k → meaning p.nodes k = some t → eval m t

def TableHolds (ns : Array Node) (m : Model) (rows : Entries) : Prop :=
  ∀ ord ref, rows.lookup ord = some ref → Holds ns m ref

inductive Rule where
  | asserted
  | andElim (parent operand : Nat)
  | symm (parent : Nat)
  | transTwo (first second : Nat)

structure Row where
  ordinal : Nat
  conclusion : Nat
  rule : Rule

def rule : SE → Option Rule
  | .list [.atom "asserted"] => some .asserted
  | .list [.atom "and-elim", p, i] => return .andElim (← TypedOr.nat p) (← TypedOr.nat i)
  | .list [.atom "symm", p] => .symm <$> TypedOr.nat p
  | .list [.atom "trans-two", p, q] => return .transTwo (← TypedOr.nat p) (← TypedOr.nat q)
  | _ => none

def row : SE → Option Row
  | .list [.atom "node", n, c, r] => return ⟨← TypedOr.nat n, ← TypedOr.nat c, ← rule r⟩
  | _ => none

/-- Extensions are Boolean equality wrappers over exact, existing base
operands only. The operand types must agree; no new leaves are introduced. -/
def extend (base : Array Node) (ns : Array Node) : SE → Option (Array Node)
  | .list [.atom "eq", k, l, r] => do
      guard ((← TypedOr.nat k) == ns.size)
      let left ← TypedOr.nat l
      let right ← TypedOr.nat r
      let x ← base[left]?
      let y ← base[right]?
      guard (decide (x.ty = y.ty))
      return ns.push ⟨boolSort, eqKey x.ty, [left,right], x.weight + y.weight + 1,
        eqTerm x.ty x.expanded y.expanded⟩
  | _ => none

def decode (base : Array Node) (bytes : ByteArray) : Option (Array Node × List Row) := do
  guard (bytes.size ≤ 65536 && wireBytes bytes)
  let some [.list [.atom "typed-or-replay-table-v1", .list (.atom "terms" :: terms),
    .list (.atom "nodes" :: nodes)]] := readForms bytes.data.toList | none
  return (← terms.foldlM (extend base) base, ← nodes.mapM row)

structure Equality (ns : Array Node) (ref : Nat) where
  sort : SE
  leftRef : Nat
  rightRef : Nat
  left : SE
  right : SE
  expanded : meaning ns ref = some (eqTerm sort left right)

def equality (ns : Array Node) (ref : Nat) : Option (Equality ns ref) := do
  let n ← ns[ref]?
  let [l,r] := n.kids | none
  let x ← ns[l]?
  let y ← ns[r]?
  guard (decide (x.ty = y.ty ∧ n.key = eqKey x.ty))
  if h : meaning ns ref = some (eqTerm x.ty x.expanded y.expanded) then
    some ⟨x.ty, l, r, x.expanded, y.expanded, h⟩
  else none

/-- A checked row is justified by an input or exact references to earlier
rows. The witnesses contain no statement of truth about an unsupported node. -/
inductive Checked (p : LinkedPacket) (ns : Array Node) (prev : Entries) (out : Nat) where
  | input (source : Asserted.Source) (t : SE)
      (origin : Asserted.sourceRef p source = some out) (baseTerm : meaning p.nodes out = some t)
      (result : meaning ns out = some t)
  | andElim (ord parent : Nat) (terms : List SE) (child : SE) (i : Nat)
      (prior : prev.lookup ord = some parent) (parentTerm : meaning ns parent = some (andTerm terms))
      (result : meaning ns out = some child) (operand : terms[i]? = some child)
  | symm (ord parent : Nat) (s x y : SE) (prior : prev.lookup ord = some parent)
      (premise : meaning ns parent = some (eqTerm s x y)) (result : meaning ns out = some (eqTerm s y x))
  | transTwo (ord₁ ord₂ first second : Nat) (s x y z : SE)
      (prior₁ : prev.lookup ord₁ = some first) (prior₂ : prev.lookup ord₂ = some second)
      (premise₁ : meaning ns first = some (eqTerm s x y)) (premise₂ : meaning ns second = some (eqTerm s y z))
      (result : meaning ns out = some (eqTerm s x z))

def Checked.parents {p ns prev out} : Checked p ns prev out → List Nat
  | .input .. => []
  | .andElim n .. | .symm n .. => [n]
  | .transTwo n m .. => [n,m]

def Checked.sources {p ns prev out} : Checked p ns prev out → List Asserted.Source
  | .input s .. => [s]
  | _ => []

def certify (p : LinkedPacket) (a : Asserted.Projection) (ns : Array Node) (prev : Entries)
    (r : Row) : Option (Checked p ns prev r.conclusion) := do
  let out := r.conclusion
  if r.ordinal == 0 || r.ordinal ≥ a.proofNodes || (prev.lookup r.ordinal).isSome then none else
    match r.rule with
    | .asserted =>
        let l ← a.leaves.find? (fun l => l.ordinal == r.ordinal)
        guard (l.conclusion == out)
        let t ← meaning p.nodes out
        if h : Asserted.sourceRef p l.source = some out ∧ meaning p.nodes out = some t ∧
            meaning ns out = some t then some (.input l.source t h.1 h.2.1 h.2.2) else none
    | .andElim ord i =>
        let parent ← prev.lookup ord
        let n ← ns[parent]?
        guard (n.kids[i]? == some out)
        let .list [_, _, .list xs] := n.expanded | none
        let t ← meaning ns out
        if h : prev.lookup ord = some parent ∧ meaning ns parent = some (andTerm xs) ∧
            meaning ns out = some t ∧ xs[i]? = some t then
          some (.andElim ord parent xs t i h.1 h.2.1 h.2.2.1 h.2.2.2)
        else none
    | .symm ord =>
        let parent ← prev.lookup ord
        let a ← equality ns parent
        let b ← equality ns out
        guard (a.leftRef == b.rightRef && a.rightRef == b.leftRef)
        if h : prev.lookup ord = some parent ∧ meaning ns out = some (eqTerm a.sort a.right a.left) then
          some (.symm ord parent a.sort a.left a.right h.1 a.expanded h.2)
        else none
    | .transTwo ord₁ ord₂ =>
        let first ← prev.lookup ord₁
        let second ← prev.lookup ord₂
        let a ← equality ns first
        let b ← equality ns second
        let c ← equality ns out
        guard (a.leftRef == c.leftRef && a.rightRef == b.leftRef && b.rightRef == c.rightRef)
        if h : prev.lookup ord₁ = some first ∧ prev.lookup ord₂ = some second ∧
            meaning ns second = some (eqTerm a.sort a.right b.right) ∧
            meaning ns out = some (eqTerm a.sort a.left b.right) then
          some (.transTwo ord₁ ord₂ first second a.sort a.left a.right b.right h.1 h.2.1 a.expanded h.2.2.1 h.2.2.2)
        else none

def run (p : LinkedPacket) (a : Asserted.Projection) (ns : Array Node) (prev : Entries) :
    List Row → Option Entries
  | [] => some prev
  | r :: rs => match certify p a ns prev r with
    | none => none
    | some _ => run p a ns ((r.ordinal,r.conclusion) :: prev) rs

structure Result where
  packet : LinkedPacket
  terms : Array Node
  entries : Entries

def validate (dag asserted table : ByteArray) : Option Result := do
  let p ← decodeLinked true dag
  let a ← Asserted.decode asserted
  if Asserted.check p a then
    let (ns, rows) ← decode p.nodes table
    if rows.isEmpty then none else return ⟨p, ns, ← run p a ns [] rows⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay
