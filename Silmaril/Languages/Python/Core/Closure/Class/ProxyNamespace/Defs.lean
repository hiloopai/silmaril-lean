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

end Silmaril.Languages.Python.Core.Closure.Class.ProxyNamespace
