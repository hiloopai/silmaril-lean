module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.Class.Defs

/-! Literal docstrings are definition-time values. Checked reads use the live
binding and never invoke the function or create an inherited class attribute. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LiteralDoc

open Source (Expr Stmt Scope)
open Core.Closure (Failure Function Heap Value)

def key : Core.Module.Dictionary.Atom := .text (Core.Text.ofString "__doc__")

/-- Only a literal text expression at the head of a suite is documentation.
Bytes and concatenation of exact string literals are inert, but not docstrings. -/
def prefix? : Stmt → Option (Option Core.Text)
  | .expression (.text points) => (Core.Text.ofPoints? points).map some
  | .expression (.bytes _) => some none
  | .expression (.binary .add (.text left) (.text right)) => do
    let _ ← Core.Text.ofPoints? left
    let _ ← Core.Text.ofPoints? right
    return none
  | _ => none

def capture (heap : Heap) (fn : Function) (doc : Core.Text) : Function × Heap :=
  let (slot, reached) := heap.allocate (.dictionaryData [(key, .text doc)])
  ({ fn with attributeSlot := some slot }, reached)

def readFunction (heap : Heap) (fn : Function) : Except Failure Value := do
  let some slot := fn.attributeSlot | return .none
  let some (some (.dictionaryData entries)) := heap.lookup slot | throw .unsupportedPreparedCall
  return ((Core.Module.Dictionary.lookup entries key).map Value.ofTupleElement).getD .none

def readObject (heap : Heap) : Value → Except Failure Value
  | .function fn => readFunction heap fn
  | .linkedClass cls => do
    let some live := Core.Closure.Heap.liveClassDefinition heap cls | throw .unsupportedClass
    unless live.metaclass.isNone && live.copiedNamespace.isNone do throw .unsupportedClass
    return ((Core.Closure.Class.ownedField live "__doc__").map Value.ofTupleElement).getD .none
  | _ => .error .unsupportedPreparedCall

inductive Target where
  | moduleDoc
  | objectDoc (name : String)

inductive Test where
  | textEq (expected : Core.Text)
  | isNone

structure Plan where
  target : Target
  test : Test

def target? (scope : Scope) : Expr → Option Target
  | .name "__doc__" => (globalReference? scope "__doc__").map fun _ => .moduleDoc
  | .attribute (.name name) "__doc__" => (globalReference? scope name).map fun _ => .objectDoc name
  | _ => none

def check? (scope : Scope) : Stmt → Option Plan
  | .assert_ (.comparison left [(.eq, .text points)]) none => do
    return ⟨← target? scope left, .textEq (← Core.Text.ofPoints? points)⟩
  | .assert_ (.comparison left [(.is_, .none_)]) none => do
    return ⟨← target? scope left, .isNone⟩
  | _ => none

def run (heap : Heap) (read : String → Except Failure Value) (plan : Plan) : Except Failure Unit := do
  let value ← match plan.target with
    | .moduleDoc => read "__doc__"
    | .objectDoc name => read name >>= readObject heap
  let passed ← match plan.test, value with
    | .isNone, .none => pure true
    | .isNone, _ => pure false
    | .textEq expected, .text actual => pure (expected.points == actual.points)
    | .textEq _, .none => pure false
    | _, _ => throw .unsupportedPreparedCall
  unless passed do throw (.defined .assertionError)

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LiteralDoc
