module

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! Owned ordinary-function attribute storage, distinct from a code key. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.FunctionAttributes

/-- Ordinary user names only. Stock descriptor and special attribute
behavior is outside this store. -/
def plain (field : String) : Bool := !field.startsWith "__"

/-- Called at creation, not when an existing function is later assigned to
an alias. A second creation of the same code gets separate empty storage. -/
def create (heap : Heap) (function : Function) : Function × Heap :=
  let (slot, reached) := heap.allocate (.dictionaryData [])
  ({ function with attributeSlot := some slot }, reached)

def storage (heap : Heap) (fn : Function) (field : String) : Except Failure
    (CellId × List Core.Module.Dictionary.Entry) := do
  unless plain field do throw .unsupportedClass
  let some slot := fn.attributeSlot | throw .unsupportedClass
  let some (some (.dictionaryData entries)) := heap.lookup slot | throw .unsupportedClass
  return (slot, entries)

def read (heap : Heap) (fn : Function) (field : String) : Except Failure Value := do
  let (_, entries) ← storage heap fn field
  let some value := Core.Module.Dictionary.lookup entries (.text (Core.Text.ofString field))
    | throw (.defined (.raisedInstance (.message .attributeError
        (Core.Text.ofString s!"'function' object has no attribute '{field}'"))))
  return Value.ofTupleElement value

/-- A checked ordinary integer store at the same owned address. -/
def update (heap : Heap) (fn : Function) (field : String) (value : Value) : Except Failure (CellId × Value) := do
  let (slot, entries) ← storage heap fn field
  let .int integer := value | throw .unsupportedClass
  return (slot, .dictionaryData (Core.Module.Dictionary.insertEntry
    (.text (Core.Text.ofString field), Core.Module.TupleDispatch.Element.int integer) entries))

def write (heap : Heap) (receiver : Value) (field : String) (value : Value) : Except Failure Heap := do
  let .function fn := receiver | throw .unsupportedClass
  let (slot, contents) ← update heap fn field value
  let some reached := heap.write slot contents | throw .unsupportedClass
  return reached

end Silmaril.Languages.Python.Core.Closure.FunctionAttributes
