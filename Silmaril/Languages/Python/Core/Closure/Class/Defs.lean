module

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! # Ordinary linked class namespaces and construction -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Class

abbrev Fields := List (String × Core.Module.TupleDispatch.Element)

inductive Builder where
  | missing
  | stock
  | nonCallable
  | unsupported
  deriving DecidableEq, Repr

inductive Read (layout : Layout) where
  | literal (value : Core.Module.TupleDispatch.Element)
  | namespaceName (name : String)
  | capture (name : String) (slot : CaptureSlot layout)
  deriving Repr

structure Plan (layout : Layout) (operand : Type) where
  name : String
  base : Option operand
  assignments : List (String × Read layout)

def reserved (name : String) : Bool := name.startsWith "__"

def unboundFreeName (name : String) : RuntimeError :=
  .raisedInstance (.message .nameError (Core.Text.ofString
    s!"cannot access free variable '{name}' where it is not associated with a value in enclosing scope"))

def Read.eval {layout : Layout} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (fields : Fields) : Read layout → Except Failure Value
  | .literal value => .ok (Value.ofTupleElement value)
  | .namespaceName name =>
    match fields.lookup name with
    | some value => .ok (Value.ofTupleElement value)
    | none => (globals name).elim (.error (.defined (.nameError name))) .ok
  | .capture name slot =>
    match fields.lookup name with
    | some value => .ok (Value.ofTupleElement value)
    | none => heap.read (frame.captureCell slot) (unboundFreeName name)

def bindField (fields : Fields) (name : String) (value : Core.Module.TupleDispatch.Element) : Fields :=
  if (fields.lookup name).isSome then
    fields.map fun entry => if entry.1 = name then (name, value) else entry
  else fields ++ [(name, value)]

def runBody {layout : Layout} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (assignments : List (String × Read layout)) : Except Failure Fields :=
  assignments.foldlM (init := []) fun fields (name, read) => do
    let value ← read.eval globals heap frame fields
    let some scalar := value.tupleElement? | throw .unsupportedClass
    return bindField fields name scalar

def Heap.liveClass (heap : Heap) (definition : LinkedClass) : Bool :=
  match heap.lookup definition.identity with
  | some (some (.linkedClass stored)) => decide (stored = definition)
  | _ => false

def typeError (message : String) : RuntimeError :=
  .raisedInstance (.message .typeError (Core.Text.ofString message))

inductive Base where
  | object
  | linked (identity : CellId)
  | rejects (error : RuntimeError)

/-- Scalar non-type bases in this profile select a stock metaclass whose
three-argument call fails after the body. Other metaclasses are outside it. -/
def selectBase (heap : Heap) : Option Value → Except Failure Base
  | none | some .stockObjectClass => .ok .object
  | some (.linkedClass definition) =>
    if Heap.liveClass heap definition then .ok (.linked definition.identity) else .error .unsupportedClass
  | some .none => .ok (.rejects (typeError "NoneType takes no arguments"))
  | some (.int _) => .ok (.rejects (typeError "int expected at most 2 arguments, got 3"))
  | some (.bool _) => .ok (.rejects (typeError "bool expected at most 1 argument, got 3"))
  | some (.stockObject identity) =>
    if heap.hasStockObject identity then .ok (.rejects (typeError "object() takes no arguments"))
    else .error .unsupportedClass
  | _ => .error .unsupportedClass

/-- Evaluate the implicit module read and then the assignments. A rejected
metaclass call cannot publish the class. The body has a fresh namespace. -/
def build {layout : Layout} (globals : String → Option Value) (heap : Heap) (frame : Frame layout)
    (name : String) (base : Option Value) (assignments : List (String × Read layout)) :
    Except Failure LinkedClass := do
  let selected ← selectBase heap base
  let some value := globals "__name__" | throw (.defined (.nameError "__name__"))
  let .text moduleName := value | throw .unsupportedClass
  let fields ← runBody globals heap frame assignments
  match selected with
  | .rejects error => throw (.defined error)
  | .object => return ⟨⟨heap.next⟩, name, moduleName, none, fields⟩
  | .linked identity => return ⟨⟨heap.next⟩, name, moduleName, some identity, fields⟩

def instanceDictionary (heap : Heap) : Value → Except Failure Value
  | .linkedInstance instanceValue =>
    match heap.lookup instanceValue.identity, heap.lookup instanceValue.classId with
    | some (some (.linkedInstance stored)), some (some (.linkedClass definition)) =>
      if stored = instanceValue && definition.identity = instanceValue.classId &&
          (heap.dictionaryEntries? instanceValue.dictionary).isSome then
        .ok (.dictionary instanceValue.dictionary)
      else .error .unsupportedClass
    | _, _ => .error .unsupportedClass
  | _ => .error .unsupportedClass

end Silmaril.Languages.Python.Core.Closure.Class
