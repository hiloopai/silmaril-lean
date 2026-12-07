module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Defs
public import Silmaril.Cerberus.Bmc.BaseWitness.Defs
public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics

open GuardBinding.Semantics (Loaded)
open GuardBinding.Semantics.Decision (wireName minName maxName)
open MemoryAssertions (AstSort)
open WritePayload.Semantics (LoadedTy BaseLoaded)

abbrev Event := Fin Branch.Rows
inductive EventType where
  | load | store | rmw | other
  deriving DecidableEq

/-- The opaque tags in the write valuation represent non-integer payloads in
this fragment. Accessors on other constructors have fixed arbitrary results;
no constraint on these results is needed for the integer consequence. -/
structure Selectors where
  wrongBase : Nat → BaseLoaded
  wrongArray : BaseLoaded → Nat
  wrongIntPayload : Nat → Loaded
  wrongPtrPayload : Loaded → Nat
  ptrSpecified : Nat → Bool
  arraySpecified : Nat → Bool
  specifiedArray : Nat → Int → BaseLoaded
  wrongArrayContents : Nat → Int → BaseLoaded

structure Valuation where
  write : WritePayload.Semantics.Valuation
  inverse : Nat → Event
  ty : Nat → EventType
  act : Nat → Bool
  rval : Nat → LoadedTy
  selectors : Selectors

abbrev Valuation.pnvi (v : Valuation) := v.write.pnvi
abbrev Valuation.guard (v : Valuation) := v.write.guard

inductive Value where
  | bool (b : Bool)
  | int (z : Int)
  | event (i : Nat)
  | eventType (t : EventType)
  | memOrder (o : ConcreteRC11.Order)
  | address (index : Int)
  | pointer (p : PointerSupport.Semantics.Pointer)
  | loadedInt (z : Loaded)
  | loadedPointer (tag : Nat)
  | loadedArray (tag : Nat)
  | array (tag : Nat)
  | base (x : BaseLoaded)
  | loaded (x : LoadedTy)
  | typeValue (x : GuardBinding.Semantics.Value)
  deriving DecidableEq

def Selectors.getBase (s : Selectors) : LoadedTy → BaseLoaded
  | .base x => x
  | .other x => s.wrongBase x

def Selectors.getArray (s : Selectors) : LoadedTy → Nat
  | .base x => s.wrongArray x
  | .other x => x

def Selectors.getIntPayload (s : Selectors) : BaseLoaded → Loaded
  | .integer x => x
  | .other x => s.wrongIntPayload x

def Selectors.getPtrPayload (s : Selectors) : BaseLoaded → Nat
  | .integer x => s.wrongPtrPayload x
  | .other x => x

def Selectors.select (s : Selectors) (tag : Nat) (i : Int) : BaseLoaded :=
  if s.arraySpecified tag then s.specifiedArray tag i else s.wrongArrayContents tag i

def Value.asBool : Value → Option Bool
  | .bool b => some b
  | _ => none

def apply (v : Valuation) : PointerSupport.Semantics.Algebra Value := fun op name s args =>
  match op, args with
  | "true", [] => some (.bool true)
  | "uninterpreted", [] =>
    if s = .bool then some (.bool (v.guard.bool name))
    else if s = .int then some (.int (v.guard.int name))
    else if s = ptr then some (.pointer (v.pnvi.pointer name))
    else if s = vint then some (.loadedInt (v.guard.loaded name)) else none
  | "uninterpreted", [.event i] =>
    if name == wireName "rf_inv!155" then some (.event (v.inverse i).val)
    else if name == wireName "guard!162" then some (.bool (v.act i))
    else if name == wireName "etype!161" then some (.eventType (v.ty i))
    else if name == wireName "wval!156" then some (.loaded (v.write.wval i))
    else if name == wireName "rval!157" then some (.loaded (v.rval i))
    else if name == wireName "addr!159" then some (.address (v.pnvi.location.baseIndex i)) else none
  | "uninterpreted", [.event i, .event j] =>
    if name == wireName "same_loc!154" then some (.bool (v.pnvi.location.sameLoc i j)) else none
  | "constructor", [] =>
    if s = event then .event <$> PointerSupport.Semantics.eventId name
    else if name == wireName "Store" then some (.eventType .store)
    else if name == wireName "Load" then some (.eventType .load)
    else if name == wireName "RMW" then some (.eventType .rmw) else none
  | "constructor", [.loadedInt x] =>
    if name == wireName "base_loaded_int" then some (.base (.integer x)) else none
  | "constructor", [.base x] =>
    if name == wireName "loaded_ty_base" then some (.loaded (.base x)) else none
  | "is", [.loaded x] =>
    if name == wireName "loaded_ty_base" then some (.bool (match x with | .base _ => true | _ => false)) else none
  | "is", [.base x] =>
    let k := match x with | .integer _ => true | _ => false
    if name == wireName "base_loaded_int" then some (.bool k)
    else if name == wireName "base_loaded_ptr" then some (.bool !k) else none
  | "is", [.loadedInt x] =>
    if name == wireName "specified_Int" then some (.bool x.isSpecified)
    else if name == wireName "unspecified_Int" then some (.bool !x.isSpecified) else none
  | "is", [.loadedPointer x] =>
    if name == wireName "specified_Ptr_PNVI" then some (.bool (v.selectors.ptrSpecified x))
    else if name == wireName "unspecified_Ptr_PNVI" then some (.bool !(v.selectors.ptrSpecified x)) else none
  | "is", [.loadedArray x] =>
    if name == wireName ("specified_" ++ arrayName) then some (.bool (v.selectors.arraySpecified x))
    else if name == wireName ("unspecified_" ++ arrayName) then some (.bool !(v.selectors.arraySpecified x)) else none
  | "accessor", [.loaded x] =>
    if name == wireName "_loaded_ty_base" then some (.base (v.selectors.getBase x))
    else if name == wireName "_loaded_ty_array" then some (.loadedArray (v.selectors.getArray x)) else none
  | "accessor", [.base x] =>
    if name == wireName "_base_loaded_int" then some (.loadedInt (v.selectors.getIntPayload x))
    else if name == wireName "_base_loaded_ptr" then some (.loadedPointer (v.selectors.getPtrPayload x)) else none
  | "accessor", [.loadedArray x] =>
    if name == wireName ("get_" ++ arrayName) then some (.array x) else none
  | "accessor", [.loadedInt x] =>
    if name == wireName "get_Int" then some (.int (v.guard.field x)) else none
  | "accessor", [.pointer x] =>
    if name == wireName "get_addr" then some (.address x.index) else none
  | "accessor", [.address x] =>
    if name == wireName "get_index_pnvi" then some (.int x) else none
  | "select", [.array t,.int i] => some (.base (v.selectors.select t i))
  | "ite", [.bool b,x,y] => some (if b then x else y)
  | "sub", [.int x,.int y] => some (.int (x-y))
  | "le", [.int x,.int y] => some (.bool (decide (x ≤ y)))
  | "ge", [.int x,.int y] => some (.bool (decide (y ≤ x)))
  | "not", [.bool x] => some (.bool !x)
  | "implies", [.bool x,.bool y] => some (.bool (!x || y))
  | "eq", [x,y] => some (.bool (decide (x = y)))
  | "and", xs => (fun bs => .bool (bs.all id)) <$> xs.mapM Value.asBool
  | "or", xs => (fun bs => .bool (bs.any id)) <$> xs.mapM Value.asBool
  | _, _ => none

/-- Evaluate actual DAG references and recover tester operands from actual
declaration parameters. All well-sorted branch operands have values. A wrong
selector has a fixed interpretation; an unselected `ite` arm contributes no constraint. -/
def evalWith (algebra : PointerSupport.Semantics.Algebra Value) (a : MemoryAssertions.Capture) : Nat → Nat → Option Value
  | 0, _ => none
  | n+1, i => do
    match ← a.terms[i]? with
    | .int z => return .int z
    | .app d args =>
      let decl ← a.decls[d]?
      let s ← a.sorts[decl.range]?
      let nm ← if decl.op == "is" then (testerCtor a decl.parameters).map (·.name) else some decl.name
      algebra decl.op nm s (← args.mapM (evalWith algebra a n))

def evalTreeWith (algebra : PointerSupport.Semantics.Algebra Value) (a : MemoryAssertions.Capture) : Nat → Tree → Option Value
  | 0, _ => none
  | n+1, .ref _ i => evalWith algebra a (n+1) i
  | n+1, .test _ name _ x => do
    algebra "is" (wireName name) .bool [← evalTreeWith algebra a n x]
  | n+1, .app s op nm _ xs => do
    algebra op (wireName nm) s (← xs.mapM (evalTreeWith algebra a n))

abbrev eval (v : Valuation) := evalWith (apply v)
abbrev evalTree (v : Valuation) := evalTreeWith (apply v)

abbrev Read := Fin 2

def readEvent (r : Read) : Event := if r.val == 0 then 2 else 5

def readPtrName (r : Read) := if r.val == 0 then "_501_518!79" else "_506_570!131"
def readValueName (r : Read) := if r.val == 0 then "load__501_518!139" else "load__506_570!142"

def ev (i : Event) := ctor event (PointerSupport.eventName i.val)
def readClause (arr : AstSort) (r : Read) := formula arr (ev (readEvent r)) (ua ptr (readPtrName r))
def typeAt (i : Event) : EventType := if i == 2 || i == 5 then .load else .store

def typeClause (i : Event) := eq (etype (ev i)) (ctor eventType (if typeAt i == .load then "Load" else "Store"))

def guardClause (i : Event) := eq (guard (ev i)) (guardTerm i.val)
def valueClause (r : Read) := eq (rval (ev (readEvent r)))
  (ctor loaded "loaded_ty_base" [ctor base "base_loaded_int" [ua vint (readValueName r)]])

def term (c : Capture) (group : String) (i : Event) : Option Nat := do
  let xs ← c.ast.groups.lookup group
  let a ← xs.find? (fun a => a.aid == i.val)
  return a.term

def checkTerm (c : Capture) (group : String) (i : Event) (p : Tree) : Bool :=
  (term c group i).any (fun n => matchesTree c.ast 40 n p)

def evalTerm (v : Valuation) (c : Capture) (group : String) (i : Event) : Option Value :=
  (term c group i).bind (eval v c.ast 40)

/-- Exact actual references for RF and the Common definitions of its operands. -/
def Holds (v : Valuation) (c : Capture) : Prop :=
  (∀ i : Event, evalTerm v c "guard" i = some (.bool true) ∧ evalTerm v c "type" i = some (.bool true)) ∧
  ∀ r : Read, evalTerm v c "rval" (readEvent r) = some (.bool true) ∧
    evalTerm v c "rf" (readEvent r) = some (.bool true)

instance (v : Valuation) (c : Capture) : Decidable (Holds v c) := by
  unfold Holds
  infer_instance

/-- Match the shared exact template with the carrier and operand names inlined,
so interpretation of both read terms depends on the same guard/load valuation. -/
def Exact (c : Capture) (arr : AstSort) : Prop :=
  arraySort c.ast = some arr ∧
  (∀ i : Event, checkTerm c "guard" i (guardClause i) = true ∧ checkTerm c "type" i (typeClause i) = true) ∧
  ∀ r : Read, checkTerm c "rval" (readEvent r) (valueClause r) = true ∧
    checkTerm c "rf" (readEvent r) (readClause arr r) = true

instance (c : Capture) (arr : AstSort) : Decidable (Exact c arr) := by
  unfold Exact
  infer_instance

def primitive (v : Valuation) (r : Read) : Loaded := v.guard.loaded (wireName (readValueName r))
def src (v : Valuation) (r : Read) : Event := v.inverse (readEvent r).val

def offset (v : Valuation) (r : Read) : Int :=
  (v.pnvi.pointer (wireName (readPtrName r))).index - v.pnvi.location.baseIndex (src v r).val

def literal (i : WritePayload.Semantics.Ordinary) : Int := (WritePayload.Semantics.store i).literal

/-- Specialization of the operands of an exact Common read root. The finite
witness is indexed by installed Event order. Only scalar store values are
required; non-store source Events are rejected by the type conjunct. -/
structure ScalarReadSpecializes (v : Valuation) (r : Read) (source : Event)
    (w : BaseWitness.Witness Branch.Rows) (active : Event → Bool) : Prop where
  inverse : src v r = source
  selector : w.rfInv (readEvent r) = source
  readKind : (w.kind (readEvent r)).isRead = true
  readActive : active (readEvent r) = true
  readGuard : v.act (readEvent r).val = active (readEvent r)
  sourceGuard : v.act source.val = active source
  sourceType : v.ty source.val = typeAt source
  sourceKind : (w.kind source).isWrite = decide (typeAt source = .store)
  location : v.pnvi.location.sameLoc (readEvent r).val source.val = w.sameLoc (readEvent r) source
  operands : ∃ x : Loaded,
    v.rval (readEvent r).val = LoadedTy.int x ∧
    w.value.readSpecified (readEvent r) = x.isSpecified ∧
    w.value.integerRange (readEvent r) = some
      (decide (v.guard.int (wireName minName) ≤ v.guard.field x) &&
        decide (v.guard.field x ≤ v.guard.int (wireName maxName))) ∧
    (typeAt source = .store → ∃ y : Loaded,
      v.write.wval source.val = LoadedTy.int y ∧
      w.value.unspecified (readEvent r) source = !y.isSpecified ∧
      (y.isSpecified = true → w.value.readEqIndexed (readEvent r) source = decide (x = y)))

/-- A result about the source chosen by the admitted valuation. The initial
case deliberately survives this pass; it constrains the read to signed range. -/
structure ReadResult (v : Valuation) (r : Read) : Prop where
  store : v.ty (src v r).val = .store
  sourceActive : PointerSupport.Semantics.active v.pnvi (src v r) = true
  orderedLocation : v.pnvi.location.sameLoc (readEvent r).val (src v r).val = true
  offsetZero : offset v r = 0
  readValue : v.rval (readEvent r).val = LoadedTy.int (primitive v r)
  payload : ((src v r).val = 0 ∧ ∃ z, primitive v r = .specified z ∧
      TargetBounds.low ≤ z ∧ z ≤ TargetBounds.high) ∨
    ∃ i : WritePayload.Semantics.Ordinary, src v r = WritePayload.Semantics.row i ∧
      primitive v r = .specified (literal i)

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {c : Capture}

structure Attributed (l : Linked s m c) where
  array : AstSort
  exactTerms : Exact c array

def attach (l : Linked s m c) : Option (Attributed l) := do
  let a ← arraySort c.ast
  if h : Exact c a then some ⟨a,h⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics
