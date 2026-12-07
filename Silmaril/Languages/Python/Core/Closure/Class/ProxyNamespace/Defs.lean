module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs

/-! Read-only type-namespace observation for nonescaping class dictionary views. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Class.ProxyNamespace

/-- An exact runtime type of a checked dictionary view. This is not a
Python value and cannot be returned to user code. -/
inductive ViewType where
  | mappingProxy
  deriving DecidableEq

/-- For a class with default metaclass, `__dict__` uses the stock `type`
data descriptor. Its dictionary view has exact type `mappingproxy`. No user descriptor runs
and the temporary view's identity is not observable through this projection. -/
def viewType (heap : Heap) : Value → Except Failure ViewType
  | .linkedClass owner => do
    let some live := heap.liveClassDefinition owner | throw .unsupportedPreparedCall
    unless live.metaclass.isNone do throw .unsupportedPreparedCall
    return .mappingProxy
  | _ => .error .unsupportedPreparedCall

/-- The own keys of CPython 3.13.5's immutable `mappingproxy` type, not
inherited `object` members; see `PyDictProxy_Type` in `Objects/descrobject.c`.
The differential check compares the complete key set against that interpreter. -/
def ViewType.ownKeys : ViewType → List String
  | .mappingProxy => ["__new__", "__repr__", "__hash__", "__str__", "__lt__", "__le__", "__eq__", "__ne__",
      "__gt__", "__ge__", "__iter__", "__or__", "__ror__", "__ior__", "__len__", "__getitem__", "__contains__",
      "get", "keys", "values", "items", "copy", "__class_getitem__", "__reversed__", "__doc__"]

def ViewType.contains (kind : ViewType) (key : Core.Text) : Bool :=
  kind.ownKeys.any fun name => Core.Text.ofString name == key

/-- Check only the own modeled namespace of an ordinary linked class. An
absent dunder can denote a generated key outside this projection; do not
report it absent. In particular no inherited names or generated slots are
synthesized, and no mapping proxy can escape from this check. -/
def ownContains (heap : Heap) (receiver : Value) (key : Core.Text) : Except Failure Bool := do
  let .linkedClass owner := receiver | throw .unsupportedPreparedCall
  let some live := heap.liveClassDefinition owner | throw .unsupportedPreparedCall
  unless live.metaclass.isNone && live.copiedNamespace.isNone && live.hooks.isEmpty &&
      !(live.attributes.any fun entry => entry.1 == "__slots__") do
    throw .unsupportedPreparedCall
  let sameKey := fun name => Core.Text.ofString name == key
  if live.attributes.any (sameKey ∘ Prod.fst) || live.method.any (sameKey ∘ Prod.fst) ||
      live.suiteNamespace.any (·.any (sameKey ∘ Prod.fst)) then
    return true
  else if key.points.take 2 == [95, 95] then throw .unsupportedPreparedCall
  else return false

/-- Only ordinary linked instance layout is understood here. Reject
unmodeled special methods/slots anywhere in the lineage before dispatch
or before treating `__dict__` as the stock instance dictionary descriptor. -/
def ordinaryInstanceClass (heap : Heap) (owner : LinkedClass) : Except Failure Unit := do
  let chain ← Class.checkedLineage heap owner
  for address in chain do
    let some (some (.linkedClass live)) := heap.lookup address | throw .unsupportedClass
    unless live.metaclass.isNone && live.copiedNamespace.isNone &&
        !(live.attributes.any (Class.reserved ∘ Prod.fst)) &&
        (live.method.all fun entry => !Class.reserved entry.1 || entry.1 == "__init__") do
      throw .unsupportedClass

/-- Observe the exact dictionary linked to the reached receiver, not a
class attribute, copied entry snapshot, or replacement dictionary. -/
def instanceContains (heap : Heap) (receiver : Value) (key : Core.Text) : Except Failure Bool := do
  let .linkedInstance object := receiver | throw .unsupportedPreparedCall
  let (owner, dictionary, entries) ← Class.instanceParts heap object
  ordinaryInstanceClass heap owner
  unless dictionary.isSome do throw .unsupportedClass
  return (Core.Module.Dictionary.lookup entries (.text key)).isSome

end Silmaril.Languages.Python.Core.Closure.Class.ProxyNamespace
