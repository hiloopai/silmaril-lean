module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Decorate.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (decorate withCollected)

/-- Order the saved keys in the heap reached after all callbacks. Sorting
permutes complete decorations and discards their keys, never calling them. -/
def sortDecorated (reverse : Bool) (pairs : List (Lists.Value × Lists.Value)) : Meaning Lists.Value := fun state =>
  match StableSort.sort (fun a b => sortedBefore state.heap reverse a.2 b.2) pairs with
  | (_, some error) => .error error state
  | (sorted, none) => allocate (sorted.map Prod.fst) state

def sortedKeyItems (callback : Lists.Value → Meaning Lists.Value) (reverse : Bool)
    (items : List Lists.Value) : Meaning Lists.Value := do
  sortDecorated reverse (← decorate callback items)

def sortedKeyAt (callback : Lists.Value → Meaning Lists.Value) (source : Lists.Value)
    (reverse : Bool) : Meaning Lists.Value :=
  match sortRuneSource source with
  | some cursor => withSortRunes cursor (sortedKeyItems callback reverse)
  | none => withCollected sortedLimit Error.sortedWorkLimit source (sortedKeyItems callback reverse)

end Silmaril.Languages.Starlark.Functions.Builtins
