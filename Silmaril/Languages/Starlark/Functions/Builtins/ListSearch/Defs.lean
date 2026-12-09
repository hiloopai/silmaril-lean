module

public import Silmaril.Languages.Starlark.Lists.Comparison.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Use a fresh checked equality budget for each reached element. -/
def listSearch (heap : Heap) (needle : Lists.Value) (position : Nat) :
    List Lists.Value → Except Error (Option Nat)
  | [] => .ok none
  | field :: rest =>
    match Comparison.equalAt heap Comparison.defaultDepth field needle with
    | .error error => .error error
    | .ok true => .ok (some position)
    | .ok false => listSearch heap needle (position + 1) rest

def removeListFields (heap : Heap) (address : Address) (needle : Lists.Value) (fields : List Lists.Value) :
    Except Error (List Lists.Value) := do
  match ← listSearch heap needle 0 fields with
  | none => throw (.listValueNotFound (.listRemove address) needle)
  | some position => return fields.eraseIdx position

/-- Search the live fields only after the shared mutation guard succeeds. -/
def removeListAt (address : Address) (needle : Lists.Value) : Meaning Lists.Value := fun state =>
  (editList address (removeListFields state.heap address needle) >>= fun () => pure (.scalar .none)) state

/-- Go uses AsInt32 for the two optional bounds. A missing or None bound
selects the corresponding endpoint. -/
def listIndexBound (start : Bool) (length : Nat) : Option Lists.Value → Except Error Nat :=
  checkedWindowBound (.listIndexBoundType start) (.listIndexBoundOverflow start) length (if start then 0 else length)

def listIndexQuery (heap : Heap) (address : Address) (needle : Lists.Value)
    (start stop : Option Lists.Value) : Except Error Lists.Value := do
  let fields ← Comparison.SequenceKind.list.elements heap address
  let first ← listIndexBound true fields.length start
  let last ← listIndexBound false fields.length stop
  match ← listSearch heap needle first ((fields.drop first).take (last - first)) with
  | none => throw (.listValueNotFound (.listIndex address) needle)
  | some position => return .scalar (.int (Int.ofNat position))

/-- A read-only search leaves frozen and actively iterated receivers usable. -/
def indexListAt (address : Address) (needle : Lists.Value) (start stop : Option Lists.Value) :
    Meaning Lists.Value := fun state => fromExcept (listIndexQuery state.heap address needle start stop) state

end Silmaril.Languages.Starlark.Functions.Builtins
