module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! Checked stock sequence subscripting via a reached ordinary `__index__` slot. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedIndex

open Source (Expr Stmt Scope Name)
open Core.Closure

inductive Kind where
  | list | tuple

def Kind.display : Kind → List Expr → Expr
  | .list => .list_
  | .tuple => .tuple

def Kind.name : Kind → String
  | .list => "list"
  | .tuple => "tuple"

structure Plan (scope : Scope) where
  kind : Kind
  items : List Int
  constructorName : Name
  reference : GlobalReference scope constructorName
  expected : Int

inductive Translation (scope : Scope) : Stmt → Plan scope → Prop where
  | checked {receiver : Expr} {kind : Kind} {items : List Expr} {values : List Int}
      {constructorName : Name} {rhs : Expr} {expected : Int}
      (display : receiver = kind.display items) (literals : items.mapM integerLiteral? = some values)
      (reference : GlobalReference scope constructorName) (target : integerLiteral? rhs = some expected) :
      Translation scope (.assert_ (.comparison
        (.subscript receiver (.callWith (.name constructorName) [])) [(.eq, rhs)]) none)
        ⟨kind, values, constructorName, reference, expected⟩

def display? : (source : Expr) → Option {shape : Kind × List Expr // source = shape.1.display shape.2}
  | .list_ items => some ⟨(.list, items), rfl⟩
  | .tuple items => some ⟨(.tuple, items), rfl⟩
  | _ => none

def check? (scope : Scope) : (source : Stmt) → Option {plan // Translation scope source plan}
  | .assert_ (.comparison (.subscript receiver (.callWith (.name ctor) [])) [(.eq, rhs)]) none => do
    let ⟨(kind, items), display⟩ ← display? receiver
    guard (items.length ≤ 64)
    let reference ← globalReference? scope ctor
    match literals : items.mapM integerLiteral?, target : integerLiteral? rhs with
    | some values, some expected =>
      some ⟨⟨kind, values, ctor, reference, expected⟩, .checked display literals reference target⟩
    | _, _ => none
  | _ => none

def slot (name : Name) : Bool := name == "__index__"

def Kind.save (kind : Kind) (heap : Heap) (items : List Int) : EStateM.Result Failure Heap Value :=
  let elems := items.map Core.Module.TupleDispatch.Element.int
  match kind with
  | .list => Executor.allocateFlatList .ordinary heap elems
  | .tuple => let (value, reached) := heap.materializeFreshTuple elems; .ok value reached

structure Saved where
  kind : Kind
  sequence : Value
  ownerName : Name
  expected : Int

structure Prepared where
  saved : Saved
  receiver : LinkedInstance
  function : Function

/-- No inherited slots, descriptors or custom construction. Missing own slot
is distinct from an unsupported class shape. -/
def owner (heap : Heap) (value : Value) : Except Failure LinkedClass := do
  let .linkedClass reference := value | throw .unsupportedClass
  let some cls := heap.liveClassDefinition reference | throw .unsupportedClass
  unless cls.base.isNone && cls.hierarchy.isNone && cls.metaclass.isNone && cls.copiedNamespace.isNone &&
      cls.prepareKeywords.isNone && cls.hooks.isEmpty && cls.method.all (slot ∘ Prod.fst) &&
      !(cls.attributes.any (Class.reserved ∘ Prod.fst)) do throw .unsupportedClass
  return cls

/-- Save the exact sequence before reading the constructor; select the slot
from the constructed instance's reached type, not from an instance attribute. -/
def prepare {scope : Scope} (read : Heap → Name → Except Failure Value) (plan : Plan scope) :
    EStateM Failure Heap Prepared := do
  let sequence ← fun heap => plan.kind.save heap plan.items
  let cls ← fun heap => Executor.withHeap heap ((read heap plan.constructorName).bind (owner heap))
  let instanceValue ← fun heap => Executor.callLinkedClass .ordinary heap cls 0
  fun heap => Executor.withHeap heap do
    let .linkedInstance receiver := instanceValue | throw .unsupportedClass
    let (actual, _, _) ← Class.instanceParts heap receiver
    unless actual.identity == cls.identity do throw .unsupportedClass
    let some (_, method) := actual.method | do
      unless actual.name.toUTF8.size ≤ 100 do throw .unsupportedClass
      throw (.defined (Class.typeError s!"{plan.kind.name} indices must be integers or slices, not {actual.name}"))
    return ⟨⟨plan.kind, sequence, actual.name, plan.expected⟩, receiver, method⟩

/-- The supported CPython comparison uses a signed 64-bit `Py_ssize_t`.
`bool` returns (which currently warn in CPython) stay out of profile. -/
def settle (heap : Heap) (saved : Saved) (value : Value) : Except Failure Unit := do
  let index ← match value with
    | .int number => pure number
    | .bool _ => throw .unsupportedPreparedCall
    | other => do
      let some name := Class.valueTypeName heap other | throw .unsupportedPreparedCall
      throw (.defined (Class.typeError s!"__index__ returned non-int (type {name})"))
  if index < -(2^63 : Int) || index ≥ (2^63 : Int) then
    unless saved.ownerName.toUTF8.size ≤ 100 do throw .unsupportedPreparedCall
    throw (Executor.sequenceIndexError s!"cannot fit '{saved.ownerName}' into an index-sized integer")
  let contents := match saved.kind, saved.sequence with
    | .list, .flatList list => heap.flatListContents? list
    | .tuple, tuple => heap.flatTupleContents? tuple
    | _, _ => none
  let some contents := contents | throw .unsupportedPreparedCall
  let some item := Core.Module.sequenceItem? contents index
    | throw (Executor.sequenceIndexError s!"{saved.kind.name} index out of range")
  let .scalar (.int actual) := item | throw .unsupportedPreparedCall
  unless actual == saved.expected do throw (.defined .assertionError)

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedIndex
