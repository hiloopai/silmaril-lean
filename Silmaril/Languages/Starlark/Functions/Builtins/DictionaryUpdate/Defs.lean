module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator enterIterator restoreIterators)

/-- Write one row at a time. A rejected row leaves the accepted prefix in place. -/
def writeUpdateRows (address : Address) : List (Lists.Value × Lists.Value) → Meaning Unit
  | [] => pure ()
  | (key, value) :: rows => writeDict address key value >>= fun () => writeUpdateRows address rows

/-- Report the first repeated name in traversal order, after all keyword writes. -/
def repeatedUpdateKeyword (seen : List String) : List String → Option String
  | [] => none
  | name :: names =>
    if seen.contains name then some name else repeatedUpdateKeyword (name :: seen) names

def updateKeywords (address : Address) (keywords : List (String × Lists.Value)) : Meaning Lists.Value := do
  writeUpdateRows address (keywords.map fun (name, value) => (.string name, value))
  match repeatedUpdateKeyword [] (keywords.map Prod.fst) with
  | some name => throw (.multipleArgumentValues name)
  | none => return .scalar .none

/-- Check length before reading the two fields from any admitted cursor. -/
def updatePairFields (cursor : Cursor) : Option (Lists.Value × Lists.Value) := do
  if cursor.remaining != 2 then none
  else
    let (key, rest) ← cursor.advance
    let (value, _) ← rest.advance
    return (key, value)

def readUpdatePair (index : Nat) (pair : Lists.Value) : Meaning (Option Address × (Lists.Value × Lists.Value)) :=
  fun state =>
    match acquireIterator pair state with
    | .error error next =>
      .error (if error = .notIterable then .dictionaryUpdatePairType index pair else error) next
    | .ok (guard, cursor) next =>
      match updatePairFields cursor with
      | some fields => .ok (guard, fields) next
      | none => .error (.dictionaryUpdatePairLength index cursor.remaining) next

/-- Pair iterators stay active through later pairs and keyword writes. The
outer update restores its saved stack on both exits. -/
def updatePairCursor (address : Address) (keywords : List (String × Lists.Value))
    (cursor : Cursor) (index : Nat) (state : State) : Outcome Lists.Value :=
  match _step : cursor.advance with
  | none => updateKeywords address keywords state
  | some (pair, rest) =>
    Outcome.resume (readUpdatePair index pair state) fun (guard, key, value) reached =>
      Outcome.resume (writeDict address key value (enterIterator reached guard)) fun () next =>
        updatePairCursor address keywords rest (index + 1) next
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases _step

def updateIterable (address : Address) (source : Lists.Value) (keywords : List (String × Lists.Value)) :
    Meaning Lists.Value := fun state =>
  match acquireIterator source state with
  | .error error next =>
    .error (if error = .notIterable then .builtinType (.dictUpdate address) source else error) next
  | .ok (guard, cursor) next =>
    restoreIterators next.iterators
      (updatePairCursor address keywords cursor 0 (enterIterator next guard))

/-- A mapping contributes its reached ordered rows as a snapshot. Other
iterables yield one pair at a time before the keyword writes. -/
def updateAt (address : Address) (source : Option Lists.Value) (keywords : List (String × Lists.Value)) :
    Meaning Lists.Value :=
  match source with
  | none => updateKeywords address keywords
  | some (.dict mapping) => do
    let rows ← dictEntries mapping
    writeUpdateRows address (rows.map fun row => (row.key, row.value))
    updateKeywords address keywords
  | some source => updateIterable address source keywords

def updateCall (address : Address) (actual : Actual) : Meaning Lists.Value :=
  match actual.positional with
  | [] => updateAt address none actual.keywords
  | [source] => updateAt address (some source) actual.keywords
  | _ => throw (.builtinArity (.dictUpdate address) 0 1 actual.positional.length)

end Silmaril.Languages.Starlark.Functions.Builtins
