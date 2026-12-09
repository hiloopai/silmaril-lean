module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs

/-! # Exact classmethod wrapping of an already evaluated linked function -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.ClassMethod

/-- This is the constructor's positional profile, not `__get__` or a
Python frame entry. Other one-argument payloads are outside the model;
CPython can wrap even a non-callable and fail later. -/
def construct (arguments : List Value) : EStateM Failure Heap Value := fun heap =>
  match arguments with
  | [.function fn] =>
    let wrapper : ClassMethod := ⟨⟨heap.next⟩, fn⟩
    .ok (.classMethod wrapper) (heap.allocate (.classMethod wrapper)).2
  | [_] => .error .unsupportedPreparedCall heap
  | _ => .error (.defined (.raisedInstance (.message .typeError
      (Core.Text.ofString s!"classmethod expected 1 argument, got {arguments.length}")))) heap

/-- Read the live witness, not the claimed function of an arbitrary handle.
This is a model projection, not an implementation of attribute lookup. -/
def wrapped? (heap : Heap) (wrapper : ClassMethod) : Option Function :=
  match heap.lookup wrapper.identity with
  | some (some (.classMethod stored)) => if stored = wrapper then some stored.function else none
  | _ => none

/-- The compiler admits this explicit attribute spelling; the runtime
still requires a live wrapper. This is not general descriptor lookup. -/
def getAttribute : String := "__get__"

def selectGet (heap : Heap) : Value → Except Failure Value
  | .classMethod wrapper =>
    if (wrapped? heap wrapper).isSome then .ok (.classMethodAccess (.getter wrapper))
    else .error .unsupportedPreparedCall
  | .none => .error (Class.missingAttribute "NoneType" getAttribute)
  | .int _ => .error (Class.missingAttribute "int" getAttribute)
  | .float64 _ => .error (Class.missingAttribute "float" getAttribute)
  | .bool _ => .error (Class.missingAttribute "bool" getAttribute)
  | .text _ => .error (Class.missingAttribute "str" getAttribute)
  | .bytes _ => .error (Class.missingAttribute "bytes" getAttribute)
  | _ => .error .unsupportedPreparedCall

def owner? : Value → Option ClassMethodOwner
  | .stockBuiltin .int => some .int
  | .stockBuiltin .float => some .float
  | .stockObjectClass => some .object
  | _ => none

def ownerValue : ClassMethodOwner → Value
  | .int => .stockBuiltin .int
  | .float => .stockBuiltin .float
  | .object => .stockObjectClass

/-- With an explicit owner the receiver is not inspected. With `None`,
use the exact checked class of the receiver, not a lookup of a type name. -/
def selectOwner (heap : Heap) (receiver explicit : Value) : Except Failure ClassMethodOwner := do
  let value ← match explicit with
    | .none => match receiver with
      | .none => throw (.defined (Class.typeError "__get__(None, None) is invalid"))
      | value => Class.readStockClass heap value
    | owner => pure owner
  (owner? value).elim (.error .unsupportedPreparedCall) .ok

def selectInputs : List Value → Except Failure (Value × Value)
  | [receiver] => .ok (receiver, .none)
  | [receiver, owner] => .ok (receiver, owner)
  | [] => .error (.defined (Class.typeError " expected at least 1 argument, got 0"))
  | values => .error (.defined (Class.typeError s!" expected at most 2 arguments, got {values.length}"))

/-- Binding does not call the saved function. Successful preparation
allocates one distinct method identity, even for the same function and owner. -/
def prepareGet (heap : Heap) (wrapper : ClassMethod) (arguments : List Value) : Except Failure BoundClassMethod := do
  let (receiver, explicit) ← selectInputs arguments
  let some fn := wrapped? heap wrapper | throw .unsupportedPreparedCall
  let owner ← selectOwner heap receiver explicit
  return ⟨⟨heap.next⟩, fn, owner⟩

/-- The narrow bound-call slice only supplies the saved owner. Validate
that this is still the same method before forwarding it to the linked binder. -/
def prepareBound (heap : Heap) (method : BoundClassMethod) (arguments : List Value) :
    Except Failure (Function × Value) := do
  unless arguments.isEmpty do throw .unsupportedPreparedCall
  let some (some (.classMethodAccess (.bound stored))) := heap.lookup method.identity
    | throw .unsupportedPreparedCall
  unless stored = method do throw .unsupportedPreparedCall
  return (stored.function, ownerValue stored.owner)

end Silmaril.Languages.Python.Core.Closure.ClassMethod
