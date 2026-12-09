module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics

open GuardBinding.Semantics.Decision (wireName)
open MemoryAssertions (AstSort Row)

/-- In the admitted PNVI sorts an address has just an integer index, and a
pointer has a provenance and an address. The index is not a Raw address. -/
structure Pointer where
  provenance : Int
  index : Int
  deriving DecidableEq

structure Valuation where
  guard : GuardBinding.Semantics.Valuation
  pointer : String → Pointer
  address : String → Int
  location : SameLocation.Valuation

def Valuation.base (v : Valuation) : Int := v.address (wireName baseName)
def Valuation.decision (v : Valuation) : Bool := v.guard.bool (wireName decisionName)

def rowPtr (v : Valuation) (i : Fin Branch.Rows) : Pointer :=
  match i.val with
  | 0 => ⟨1,v.base⟩
  | 1 => v.pointer (wireName "_509_511!72")
  | 2 => v.pointer (wireName "_501_518!79")
  | 3 => v.pointer (wireName "_502_546!107")
  | 4 => v.pointer (wireName "_504_558!119")
  | _ => v.pointer (wireName "_506_570!131")

def active (v : Valuation) (i : Fin Branch.Rows) : Bool :=
  match Branch.Row.ofIndex i with
  | .yes => v.decision
  | .no => !v.decision
  | _ => true

inductive Value where
  | bool (b : Bool)
  | int (z : Int)
  | address (index : Int)
  | pointer (p : Pointer)
  | event (aid : Nat)
  | loaded (v : GuardBinding.Semantics.Loaded)
  deriving DecidableEq

def eventId (n : String) : Option Nat :=
  ([0,1,2,3,4,5] : List Nat).find? (fun i => decide (wireName (eventName i) = n))

/-- Interpret the operators appearing in the exact typed trees. The structural
link checks the declaration parameters and their signatures independently. -/
def applyDecl (v : Valuation) (op name : String) (s : AstSort) (args : List Value) : Option Value :=
  match op, args with
  | "uninterpreted", [] =>
    if s = .bool then some (.bool (v.guard.bool name))
    else if s = ptr then some (.pointer (v.pointer name))
    else if s = addr then some (.address (v.address name))
    else if s = vint then some (.loaded (v.guard.loaded name)) else none
  | "uninterpreted", [.event i] =>
    if name == wireName "addr!159" then some (.address (v.location.baseIndex i))
    else if name == wireName "addr_max!158" then some (.address (v.location.maxIndex i)) else none
  | "constructor", [] => if s = event then Value.event <$> eventId name else none
  | "constructor", [.int p,.address i] =>
    if name == wireName "ptr_pnvi" then some (.pointer ⟨p,i⟩) else none
  | "constructor", [.int i] =>
    if name == wireName "addr_pnvi" then some (.address i)
    else if name == wireName "specified_Int" then some (.loaded (.specified i)) else none
  | "accessor", [.pointer p] =>
    if name == wireName "get_addr" then some (.address p.index) else none
  | "accessor", [.address a] =>
    if name == wireName "get_index_pnvi" then some (.int a) else none
  | "eq", [.pointer a,.pointer b] => some (.bool (decide (a = b)))
  | "eq", [.address a,.address b] => some (.bool (decide (a = b)))
  | "eq", [.loaded a,.loaded b] => some (.bool (decide (a = b)))
  | "not", [.bool a] => some (.bool (!a))
  | "and", [.bool a,.bool b] => some (.bool (a && b))
  | "or", [.bool a,.bool b] => some (.bool (a || b))
  | "implies", [.bool a,.bool b] => some (.bool (!a || b))
  | "add", [.int a,.int b] => some (.int (a + b))
  | _, _ => none

abbrev Algebra (α : Type) := String → String → AstSort → List α → Option α

/-- Interpret actual AST references, never the expected pattern or the
constructed BindLet solution. Unsupported application returns `none`. -/
def evalWith {α : Type} (integer : Int → α) (app : Algebra α) (c : MemoryAssertions.Capture) :
    Nat → Nat → Option α
  | 0, _ => none
  | n+1, i => do
    match ← c.terms[i]? with
    | .int z => return integer z
    | .app d args =>
      let decl ← c.decls[d]?
      let s ← c.sorts[decl.range]?
      app decl.op decl.name s (← args.mapM (evalWith integer app c n))

def evalPatternWith {α : Type} (integer : Int → α) (app : Algebra α) : Nat → Pattern → Option α
  | 0, _ => none
  | _+1, .numeral z => some (integer z)
  | n+1, .app op name s _ args => do
    app op (wireName name) s (← args.mapM (evalPatternWith integer app n))

def eval (v : Valuation) := evalWith Value.int (applyDecl v)

def evalPattern (v : Valuation) := evalPatternWith Value.int (applyDecl v)

def queuedTerm (c : PointerSupport.Capture) (i : Fin Branch.Rows) : Option Nat := do
  let (r,slot) ← manifest[i.val]?
  let p ← c.producers.find? (fun p => p.role == r && p.slot == slot)
  return p.queued

def spanTerm (c : PointerSupport.Capture) (i : Fin Branch.Rows) (maximal : Bool) : Option Nat := do
  let grp ← c.ast.groups.lookup (if maximal then "max" else "base")
  let a ← grp.find? (·.aid == i.val)
  return a.term

def exact (c : PointerSupport.Capture) (term : Option Nat) (p : Option Pattern) : Bool :=
  term.any fun i => p.any (matchTree c.ast 10 i)

def evalTerm (v : Valuation) (c : PointerSupport.Capture) (i : Option Nat) : Option Value :=
  i.bind (eval v c.ast 10)

/-- Satisfaction of the full simplified clauses (including payload siblings)
and the actual Common base/max equations. Absent or unsupported is not true. -/
def Holds (v : Valuation) (c : PointerSupport.Capture) : Prop :=
  ∀ i : Fin Branch.Rows,
    evalTerm v c (queuedTerm c i) = some (.bool true) ∧
    evalTerm v c (spanTerm c i false) = some (.bool true) ∧
    evalTerm v c (spanTerm c i true) = some (.bool true)

instance (v : Valuation) (c : PointerSupport.Capture) : Decidable (Holds v c) :=
  inferInstanceAs (Decidable (∀ i : Fin Branch.Rows,
    evalTerm v c (queuedTerm c i) = some (.bool true) ∧
    evalTerm v c (spanTerm c i false) = some (.bool true) ∧
    evalTerm v c (spanTerm c i true) = some (.bool true)))

variable {t : TypedBranch.Capture} {o : Observations} {n : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o n u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {m : MemoryAssertions.Capture} {loc : SameLocation.Capture} {c : PointerSupport.Capture}

def RowsLinked (k : Certificate t o n u es) (m : MemoryAssertions.Capture) : Prop :=
  (∀ i : Fin Branch.Rows, i.val ∈ m.rows.map Row.aid) ∧
  ∀ i : Fin Branch.Rows,
    GuardBinding.upstreamId k.bindings (GuardBinding.Semantics.Activity.typedId k.shape (Branch.Row.ofIndex i)) = some i.val

instance (k : Certificate t o n u es) (m : MemoryAssertions.Capture) : Decidable (RowsLinked k m) := by
  unfold RowsLinked
  infer_instance

def ExactTerms (c : PointerSupport.Capture) : Prop :=
  ∀ i : Fin Branch.Rows, exact c (queuedTerm c i) (producer i.val true) = true ∧
    exact c (spanTerm c i false) (spanEquation false i.val) = true ∧
    exact c (spanTerm c i true) (spanEquation true i.val) = true

instance (c : PointerSupport.Capture) : Decidable (ExactTerms c) := by
  unfold ExactTerms
  infer_instance

structure Attributed (s : Dependencies.StaticActivity k d g) (m : MemoryAssertions.Capture)
    (loc : SameLocation.Capture) (c : PointerSupport.Capture) : Type where
  linked : PointerSupport.Linked g m loc c
  pairs : SameLocation.Linked m loc
  rows : RowsLinked k m
  terms : ExactTerms c

/-- Attach the evaluated slots to the checked capture and map each pinned
upstream ID back to its actual typed role via the provenance certificate. -/
def attach (s : Dependencies.StaticActivity k d g) (l : SameLocation.Linked m loc)
    (c : PointerSupport.Capture) : Option (Attributed s m loc c) := do
  let q ← PointerSupport.link s.link l c
  if h : RowsLinked k m ∧ ExactTerms c then some ⟨q,l,h.1,h.2⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics
