module

public import Silmaril.Languages.Starlark.Functions.Builtins.ListSearch.Defs
public import Silmaril.Languages.Starlark.Lists.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Each reached field is the left operand. Only a mismatch advances. -/
inductive ListSearches (heap : Heap) (needle : Lists.Value) :
    Nat → List Lists.Value → Except Error (Option Nat) → Prop where
  | missing (position : Nat) : ListSearches heap needle position [] (.ok none)
  | matched {position : Nat} {field : Lists.Value} {rest : List Lists.Value} :
      Comparison.EqualAt heap Comparison.defaultDepth field needle (.ok true) →
      ListSearches heap needle position (field :: rest) (.ok (some position))
  | failed {position : Nat} {field : Lists.Value} {rest : List Lists.Value} {error : Error} :
      Comparison.EqualAt heap Comparison.defaultDepth field needle (.error error) →
      ListSearches heap needle position (field :: rest) (.error error)
  | skipped {position : Nat} {field : Lists.Value} {rest : List Lists.Value}
      {out : Except Error (Option Nat)} :
      Comparison.EqualAt heap Comparison.defaultDepth field needle (.ok false) →
      ListSearches heap needle (position + 1) rest out →
      ListSearches heap needle position (field :: rest) out

inductive ListRemovalFields (heap : Heap) (address : Address) (needle : Lists.Value) :
    List Lists.Value → Except Error (List Lists.Value) → Prop where
  | missing {fields : List Lists.Value} : ListSearches heap needle 0 fields (.ok none) →
      ListRemovalFields heap address needle fields (.error (.listValueNotFound (.listRemove address) needle))
  | failed {fields : List Lists.Value} {error : Error} : ListSearches heap needle 0 fields (.error error) →
      ListRemovalFields heap address needle fields (.error error)
  | removed {fields : List Lists.Value} {position : Nat} : ListSearches heap needle 0 fields (.ok (some position)) →
      ListRemovalFields heap address needle fields (.ok (fields.take position ++ fields.drop (position + 1)))

/-- The shared list edit reaches the search only on a writable live list. -/
inductive ListRemoves (state : State) (address : Address) (needle : Lists.Value) :
    Outcome Lists.Value → Prop where
  | edit {out : Outcome Unit} : ListEdits state address (ListRemovalFields state.heap address needle) out →
      ListRemoves state address needle (Outcome.resume out fun () => pure (.scalar .none))

abbrev ListIndexBounds (start : Bool) (length : Nat) : Option Lists.Value → Except Error Nat → Prop :=
  WindowBounds (.listIndexBoundType start) (.listIndexBoundOverflow start) length (if start then 0 else length)

inductive ListIndexQueries (heap : Heap) (address : Address) (needle : Lists.Value)
    (start stop : Option Lists.Value) : Except Error Lists.Value → Prop where
  | readError {error : Error} : Comparison.SequenceKind.list.elements heap address = .error error →
      ListIndexQueries heap address needle start stop (.error error)
  | startError {fields : List Lists.Value} {error : Error} :
      Comparison.SequenceKind.list.elements heap address = .ok fields →
      ListIndexBounds true fields.length start (.error error) →
      ListIndexQueries heap address needle start stop (.error error)
  | endError {fields : List Lists.Value} {first : Nat} {error : Error} :
      Comparison.SequenceKind.list.elements heap address = .ok fields →
      ListIndexBounds true fields.length start (.ok first) →
      ListIndexBounds false fields.length stop (.error error) →
      ListIndexQueries heap address needle start stop (.error error)
  | searched {fields : List Lists.Value} {first last : Nat} {out : Except Error (Option Nat)} :
      Comparison.SequenceKind.list.elements heap address = .ok fields →
      ListIndexBounds true fields.length start (.ok first) →
      ListIndexBounds false fields.length stop (.ok last) →
      ListSearches heap needle first ((fields.drop first).take (last - first)) out →
      ListIndexQueries heap address needle start stop (match out with
        | .error error => .error error
        | .ok none => .error (.listValueNotFound (.listIndex address) needle)
        | .ok (some position) => .ok (.scalar (.int (Int.ofNat position))))

/-- Reading the window and searching it leave all of the reached state in place. -/
inductive ListIndexes (state : State) (address : Address) (needle : Lists.Value)
    (start stop : Option Lists.Value) : Outcome Lists.Value → Prop where
  | read {out : Except Error Lists.Value} : ListIndexQueries state.heap address needle start stop out →
      ListIndexes state address needle start stop (fromExcept out state)

end Silmaril.Languages.Starlark.Functions.Builtins
