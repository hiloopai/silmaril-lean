module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics

open GuardBinding.Semantics (Loaded)
open GuardBinding.Semantics.Decision (wireName)
open PointerSupport (Pattern ctor vint)
open PointerSupport.Semantics (Algebra evalWith evalPatternWith)

/-- The admitted loaded wrappers distinguish the integer base constructor
from all other base values, and base values from all other loaded values. -/
inductive BaseLoaded where
  | integer (value : Loaded)
  | other (tag : Nat)
  deriving DecidableEq

inductive LoadedTy where
  | base (value : BaseLoaded)
  | other (tag : Nat)
  deriving DecidableEq

def LoadedTy.int (l : Loaded) : LoadedTy := .base (.integer l)

def signedInt : GuardBinding.Semantics.CType := .basic (.integer (.signed .int))

/-- Same PNVI, decision, typed constants, and loaded inputs as in the
location and guard results; only the event `wval` interpretation is added. -/
structure Valuation where
  pnvi : PointerSupport.Semantics.Valuation
  wval : Nat → LoadedTy

abbrev Valuation.guard (v : Valuation) := v.pnvi.guard

inductive Value where
  | core (v : PointerSupport.Semantics.Value)
  | ctype (v : GuardBinding.Semantics.CType)
  | basic (v : GuardBinding.Semantics.BasicType)
  | itype (v : GuardBinding.Semantics.IntegerType)
  | ibase (v : GuardBinding.Semantics.IntegerBase)
  | baseLoaded (v : BaseLoaded)
  | loadedTy (v : LoadedTy)
  deriving DecidableEq

abbrev Value.int (z : Int) : Value := .core (.int z)
abbrev Value.bool (b : Bool) : Value := .core (.bool b)
abbrev Value.loaded (l : Loaded) : Value := .core (.loaded l)

def Value.asCore : Value → Option PointerSupport.Semantics.Value
  | .core v => some v
  | _ => none

def Value.asBool : Value → Option Bool
  | .core (.bool b) => some b
  | _ => none

/-- Operators of the linked write fragment. In this fragment every `is`
application has the checked `specified_Int` tester parameter. `get_Int`
on an unspecified constructor and `mod` by zero use the same fixed
interpretations as the guard evaluator. -/
def applyDecl (v : Valuation) : Algebra Value := fun op name s args =>
  match op, args with
  | "uninterpreted", [] =>
    if s = .int then some (.int (v.guard.int name))
    else Value.core <$> PointerSupport.Semantics.applyDecl v.pnvi op name s []
  | "uninterpreted", [.core (.event a)] =>
    if name = wireName "wval!156" then some (.loadedTy (v.wval a)) else none
  | "constructor", [] =>
    if s = PointerSupport.event then (fun i => .core (.event i)) <$> PointerSupport.Semantics.eventId name
    else if name = wireName "int_ibty" then some (.ibase .int)
    else if name = wireName "bool_ity" then some (.itype .bool) else none
  | "constructor", [.ibase a] =>
    if name = wireName "signed_ity" then some (.itype (.signed a)) else none
  | "constructor", [.itype a] =>
    if name = wireName "integer_bty" then some (.basic (.integer a)) else none
  | "constructor", [.basic a] =>
    if name = wireName "basic_ty" then some (.ctype (.basic a)) else none
  | "constructor", [.ctype a] =>
    if name = wireName "unspecified_Int" then some (.loaded (.unspecified a)) else none
  | "constructor", [.core (.loaded a)] =>
    if name = wireName "base_loaded_int" then some (.baseLoaded (.integer a)) else none
  | "constructor", [.baseLoaded a] =>
    if name = wireName "loaded_ty_base" then some (.loadedTy (.base a)) else none
  | "is", [.core (.loaded a)] =>
    if name = wireName "is" then some (.bool a.isSpecified) else none
  | "accessor", [.core (.loaded a)] =>
    if name = wireName "get_Int" then some (.int (v.guard.field a)) else none
  | "ite", [.core (.bool b),t,e] => some (if b then t else e)
  | "eq", [.ctype a,.ctype b] => some (.bool (decide (a = b)))
  | "eq", [.loadedTy a,.loadedTy b] => some (.bool (decide (a = b)))
  | "eq", [.core (.int a),.core (.int b)] => some (.bool (decide (a = b)))
  | "le", [.core (.int a),.core (.int b)] => some (.bool (decide (a ≤ b)))
  | "sub", [.core (.int a),.core (.int b)] => some (.int (a - b))
  | "mul", [.core (.int a),.core (.int b)] => some (.int (a * b))
  | "add", [.core (.int a),.core (.int b),.core (.int c)] => some (.int (a + b + c))
  | "mod", [.core (.int a),.core (.int b)] =>
    some (.int (if b = 0 then v.guard.modZero a else a % b))
  | "or", args => (fun bs => .bool (bs.any id)) <$> args.mapM Value.asBool
  | _, args => do
    let core ← args.mapM Value.asCore
    Value.core <$> PointerSupport.Semantics.applyDecl v.pnvi op name s core

def eval (v : Valuation) := evalWith Value.int (applyDecl v)
def evalPattern (v : Valuation) := evalPatternWith Value.int (applyDecl v)

abbrev Ordinary := Fin 3
abbrev Support := Fin 6

def store (i : Ordinary) : Store := stores[i.val]'(by exact i.isLt)

def row (i : Ordinary) : Fin Branch.Rows :=
  match i.val with | 0 => 1 | 1 => 3 | _ => 4

def active (v : Valuation) (i : Ordinary) : Bool := PointerSupport.Semantics.active v.pnvi (row i)

def queued (c : Capture) (i : Ordinary) (j : Support) : Option Nat := do
  let s := store i
  let atSlot ← s.slots[j.val]?
  let p ← c.producers.find? (fun p => p.aid == s.aid && p.slot == atSlot)
  return p.queued

def queuedPattern (i : Ordinary) (j : Support) : Option Pattern :=
  ((templates (store i) true)[j.val]?).map Prod.snd

def common (c : Capture) (aid : Nat) : Option Nat := do
  let xs ← c.ast.groups.lookup "wval"
  let a ← xs.find? (·.aid == aid)
  return a.term

def ordinaryPattern (i : Ordinary) := wvalEquation (store i).aid (operand true (store i))
def initialPattern := wvalEquation 0 unspec

def exact (c : Capture) (tm : Option Nat) (p : Option Pattern) : Bool :=
  tm.any fun i => p.any (PointerSupport.matchTree c.ast 16 i)

def evalRef (v : Valuation) (c : Capture) (tm : Option Nat) : Option Value := tm.bind (eval v c.ast 16)

def Holds (v : Valuation) (c : Capture) : Prop :=
  (∀ i : Ordinary, ∀ j : Support, evalRef v c (queued c i j) = some (.bool true)) ∧
  evalRef v c (common c 0) = some (.bool true) ∧
  ∀ i : Ordinary, evalRef v c (common c (store i).aid) = some (.bool true)

instance (v : Valuation) (c : Capture) : Decidable (Holds v c) := by
  unfold Holds
  infer_instance

def ExactTerms (c : Capture) : Prop :=
  (∀ i : Ordinary, ∀ j : Support, exact c (queued c i j) (queuedPattern i j) = true) ∧
  exact c (common c 0) (some initialPattern) = true ∧
  ∀ i : Ordinary, exact c (common c (store i).aid) (some (ordinaryPattern i)) = true

instance (c : Capture) : Decidable (ExactTerms c) := by
  unfold ExactTerms
  infer_instance

structure Attributed (s : Branch.Shape) (m : MemoryAssertions.Capture)
    (p : PointerSupport.Capture) (c : Capture) : Type where
  linked : WritePayload.Linked s m p c
  terms : ExactTerms c

def attach {s : Branch.Shape} {m : MemoryAssertions.Capture} {p : PointerSupport.Capture}
    {c : Capture} (l : WritePayload.Linked s m p c) : Option (Attributed s m p c) :=
  if h : ExactTerms c then some ⟨l,h⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics
