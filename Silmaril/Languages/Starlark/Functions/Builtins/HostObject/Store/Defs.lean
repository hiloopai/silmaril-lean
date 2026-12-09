module

public import Silmaril.Languages.Starlark.Functions.Builtins.Defs
public import Silmaril.Languages.Starlark.Frontend.Identifier.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Store

open Lists

/-- Bounds on the admitted provider's field table and spelling work. -/
def memberLimit : Nat := 128
def nameByteLimit : Nat := 64

def admittedName (name : String) : Bool :=
  name.utf8ByteSize ≤ nameByteLimit && Frontend.isAsciiIdentifierWith .pinnedGo name

/-- Go's spelling fold restricted to the admitted ASCII name boundary. -/
def foldName (name : String) : List Char :=
  (name.toList.filter (· != '_')).map Char.toLower

/-- Unit-cost Levenshtein distance using the previous row in place. -/
def distance (left right : List Char) : Nat := Id.run do
  let columns := right.toArray
  let mut row := (List.range (columns.size + 1)).toArray
  for ch in left do
    let mut diagonal := row[0]!
    row := row.set! 0 (diagonal + 1)
    for j in [:columns.size] do
      let above := row[j+1]!
      row := row.set! (j+1) (min (diagonal + (if ch == columns[j]! then 0 else 1))
        (min (above + 1) (row[j]! + 1)))
      diagonal := above
  return row[columns.size]!

/-- The pinned Go spelling rule on bounded ASCII identifiers: drop underscores,
fold case, compare byte edit distances, and break ties in field-name order. -/
def suggest (name : String) (candidates : List String) : Option String :=
  let chars := foldName name
  ((candidates.mergeSort (· ≤ ·)).foldl (fun (best : Nat × Option String) candidate =>
    let d := distance chars (foldName candidate)
    if d < best.1 then (d, some candidate) else best) ((chars.length + 1) / 2, none)).2

/-- Replace the original entry in place or append a new one. No value is cloned. -/
def put (name : String) (value : Lists.Value) : List (String × Lists.Value) → List (String × Lists.Value)
  | [] => [(name, value)]
  | entry :: rest => if entry.1 == name then (name, value) :: rest else entry :: put name value rest

/-- Provider-level decision, called only after both operands succeed and the
receiver's live cell is checked. Frozen refusal precedes all name checks. -/
def check (kind : HostObjectKind) (frozen : Bool) (fields : List (String × Lists.Value))
    (name : String) (value : Lists.Value) : Except Error (List (String × Lists.Value)) :=
  if frozen then .error (.fieldStoreFrozen kind)
  else if !admittedName name then .error (.fieldStoreNameProfile name)
  else if fields.length > memberLimit then .error (.fieldStoreMemberLimit fields.length)
  else match kind with
  | .hasFields =>
    if name.startsWith "no" then
      let names := fields.map Prod.fst
      match names.find? (fun candidate => !admittedName candidate) with
      | some bad => .error (.fieldStoreNameProfile bad)
      | none => .error (.fieldStoreName name (suggest name names))
    else
      let updated := put name value fields
      if updated.length > memberLimit then .error (.fieldStoreMemberLimit updated.length)
      else .ok updated

/-- Only live cells of the opted-in provider can be written. An ordinary
module or value is not a settable receiver, even if it supports reads. A
fault returns exactly the state reached before dispatch. -/
def write (receiver : Lists.Value) (name : String) (value : Lists.Value) : Meaning Unit := fun state =>
  match receiver with
  | .moduleObj address =>
    match state.heap[address]? with
    | none => .error (.danglingAddress address) state
    | some ⟨.hostObject kind fields, frozen⟩ =>
      match check kind frozen fields name value with
      | .error err => .error err state
      | .ok updated => .ok () { state with heap := state.heap.setIfInBounds address ⟨.hostObject kind updated, frozen⟩ }
    | some ⟨.moduleObj .., _⟩ => .error (.fieldStoreReceiver name "module") state
    | some _ => .error (.wrongCellKind address) state
  | other => .error (.fieldStoreReceiver name (typeName other)) state

end Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Store
