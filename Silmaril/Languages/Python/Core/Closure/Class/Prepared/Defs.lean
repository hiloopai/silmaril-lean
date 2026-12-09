module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs

/-! # Body phase on an already reached exact dictionary

The caller has already obtained the dictionary. This phase neither chooses a
metaclass nor obtains or calls any hook. It exposes no generic mapping protocol. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Class.Prepared

open Core.Module.Dictionary (Atom NamespaceEntry NamespaceValue Object namespaceLookup insertEntry)

abbrev Entries := List NamespaceEntry

inductive Read where
  | atom (value : Atom)
  | name (value : String)
  deriving Repr

structure Plan where
  qualname : String
  firstLine : Nat
  assignments : List (String × Read)
  deriving Repr

def key (name : String) : Atom := .text (Core.Text.ofString name)

def ordinary (name : String) : Bool := !Class.reserved name

def readable (name : String) : Bool := ordinary name ||
  ["__name__", "__module__", "__qualname__", "__firstlineno__"].contains name

def validSpace (entries : Entries) : Bool := entries.all fun (key, value) =>
  match key, value with
  | .text _, .atom _ | .text _, .emptyTuple => true
  | _, _ => false

def insert (name : String) (value : NamespaceValue) (entries : Entries) : Entries :=
  insertEntry (key name, value) entries

def readName (globals : String → Option Value) (name : String) : EStateM Failure Entries Atom := fun entries =>
  match namespaceLookup entries (key name) with
  | some (.atom value) => .ok value entries
  | some _ => .error .unsupportedClass entries
  | none =>
    match globals name with
    | none => .error (.defined (.nameError name)) entries
    | some value =>
      match value.tupleElement? with
      | some atom => .ok atom entries
      | none => .error .unsupportedClass entries

/-- Preserve each reached write, including writes preceding a defined
failure. Only normal completion writes the epilogue. -/
def Plan.run (globals : String → Option Value) (plan : Plan) : EStateM Failure Entries Unit := do
  unless plan.firstLine > 0 && plan.assignments.length ≤ 32 do throw .unsupportedClass
  let moduleName ← readName globals "__name__"
  modify (insert "__module__" (.atom moduleName))
  modify (insert "__qualname__" (.atom (key plan.qualname)))
  modify (insert "__firstlineno__" (.atom (.int plan.firstLine)))
  for (target, source) in plan.assignments do
    unless ordinary target do throw .unsupportedClass
    let value ← match source with
      | .atom value => pure value
      | .name name =>
        if readable name then readName globals name else throw .unsupportedClass
    modify (insert target (.atom value))
  modify (insert "__static_attributes__" .emptyTuple)

/-- The stock empty tuple can coexist with scalar writes on the same reached
object. Reference-bearing exec namespaces are not accepted by this rule. -/
def scalarStore (heap : Heap) (object : Object) (key value : Value) : Except Failure Class.HeapUpdate := do
  let some entries := heap.namespaceDictionaryEntries? object | throw .unsupportedDictionaryOperand
  unless validSpace entries do throw .unsupportedDictionaryOperand
  let .text name := key | throw .unsupportedDictionaryOperand
  let some atom := value.tupleElement? | throw .unsupportedDictionaryOperand
  return ⟨⟨object.address⟩, namespaceDictionaryData (insertEntry (.text name, .atom atom) entries), none⟩

/-- A copied metadata-bearing namespace is admitted only with empty bases.
The checked name/layout phase precedes the qualname validation. Only this
copy loses the `__qualname__` entry; original keys and values remain live. -/
def copyForNew (heap : Heap) (name : Core.Text) (bases : List Value)
    (metaclass : Option CellId) (entries : Entries) : Except Failure LinkedClass := do
  unless bases.isEmpty && validSpace entries do throw .unsupportedPreparedCall
  let get := fun field => namespaceLookup entries (key field)
  let some (.atom (.text moduleName)) := get "__module__" | throw .unsupportedPreparedCall
  let some (.atom (.int _)) := get "__firstlineno__" | throw .unsupportedPreparedCall
  let some .emptyTuple := get "__static_attributes__" | throw .unsupportedPreparedCall
  let some (.atom qualname) := get "__qualname__" | throw .unsupportedPreparedCall
  let hidden := ["__module__", "__qualname__", "__firstlineno__", "__static_attributes__", "__name__"].map key
  let fields ← (entries.filter (fun (label, _) => !hidden.contains label)).mapM fun (label, value) => do
    let .text label := label | throw .unsupportedPreparedCall
    let some bytes := label.utf8Bytes? | throw .unsupportedPreparedCall
    let some atom := value.atom? | throw .unsupportedPreparedCall
    return (String.fromUTF8Lossy ⟨bytes.toArray⟩, atom)
  let cls ← Class.buildExplicitTypeNew heap name bases metaclass moduleName fields
  let qualname ← match qualname with
    | .text value => pure value
    | other =>
      let some kind := Class.valueTypeName heap (Value.ofTupleElement other) | throw .unsupportedPreparedCall
      throw (.defined (Class.typeError s!"type __qualname__ must be a str, not {kind}"))
  return { cls with copiedNamespace := some ⟨qualname, entries.filter (fun (label, _) => label != key "__qualname__"), []⟩ }

end Silmaril.Languages.Python.Core.Closure.Class.Prepared
