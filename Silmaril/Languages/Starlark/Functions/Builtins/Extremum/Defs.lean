module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (SequentialCursor acquireIterator enterIterator restoreIterators)

inductive ExtremumInput where
  | iterable (source : Lists.Value)
  | positionals (values : List Lists.Value)

def unpackExtremumKey (kind : ExtremumKind) (seen : Option Lists.Value)
    (keyword : String × Lists.Value) : Except Error (Option Lists.Value) := do
  let (name, value) := keyword
  if name != "key" then throw (.extremumUnexpectedKeyword kind name)
  if seen.isSome then throw (.multipleArgumentValues name)
  match value with
  | .function _ | .builtin _ => return some value
  | _ => throw (.extremumKeyType kind value)

/-- No-positionals precedes keyword validation. One positional is an
iterable; several are themselves the sequence (no tuple allocation). -/
def unpackExtremum (kind : ExtremumKind) (actual : Actual) : Except Error (ExtremumInput × Option Lists.Value) := do
  let source ← match actual.positional with
    | [] => throw (.extremumNoArguments kind)
    | [value] => pure (.iterable value)
    | values => pure (.positionals values)
  let key ← actual.keywords.foldlM (unpackExtremumKey kind) none
  return (source, key)

def keyedExtremumArgs : Builtin → Actual → Option (ExtremumKind × ExtremumInput × Lists.Value)
  | .extremum kind, actual =>
    match unpackExtremum kind actual with
    | .ok (input, some key) => some (kind, input, key)
    | _ => none
  | _, _ => none

def acquireExtremumOther (kind : ExtremumKind) (source : Lists.Value) : Meaning (Option Address × SequentialCursor) :=
  fun state =>
    match acquireIterator source state with
    | .error .notIterable next => .error (.extremumIterable kind source) next
    | .error error next => .error error next
    | .ok (guard, cursor) next => .ok (guard, .counted cursor) next

/-- Like collection used elsewhere, acquisition returns a guard and a
cursor, not a materialized sequence of results. Dicts share the ordered
entry spine and project keys one at a time, rather than mapping it first. -/
def acquireExtremum (kind : ExtremumKind) : ExtremumInput → Meaning (Option Address × SequentialCursor)
  | .positionals values => pure (none, .counted (.items values))
  | .iterable (.dict address) => (fun rows => (some address, .counted (.dictKeys rows))) <$> dictEntries address
  | .iterable (.stringCodepoints ordinal bytes) => pure (none, .runes ordinal ⟨⟨bytes⟩, 0⟩)
  | .iterable source => acquireExtremumOther kind source

/-- Advance at most this many items. This is a reached-work budget, so a
callback or comparison fault in the prefix still wins over cutoff. -/
def extremumBudget : Nat := 1024

abbrev Candidate := Lists.Value × Lists.Value

def finishExtremum (kind : ExtremumKind) : Option Candidate → Meaning Lists.Value
  | none => throw (.extremumEmpty kind)
  | some (item, _) => pure item

/-- Compare the new key on the left in the heap reached by its callback.
Only a strict improvement replaces the incumbent's key and item together. -/
def chooseExtremum (kind : ExtremumKind) (heap : Heap) (candidate : Candidate) :
    Option Candidate → Except Error Candidate
  | none => .ok candidate
  | some best => do
    let improves ← Comparison.orderedAt heap kind.order Comparison.defaultDepth candidate.2 best.2
    return if improves then candidate else best

/-- One advance, one key call, then at most one comparison. Neither a
failed key nor a failed comparison allows any further advance. -/
def scanExtremum (kind : ExtremumKind) (key : Lists.Value → Meaning Lists.Value) :
    Nat → SequentialCursor → Option Candidate → Meaning Lists.Value
  | 0, cursor, best =>
    if cursor.exhausted then finishExtremum kind best else throw (.extremumWorkLimit kind extremumBudget)
  | fuel + 1, cursor, best =>
    match cursor.advance with
    | none => finishExtremum kind best
    | some (item, rest) => do
      let orderKey ← key item
      fun state =>
        match chooseExtremum kind state.heap (item, orderKey) best with
        | .error error => .error error state
        | .ok chosen => scanExtremum kind key fuel rest (some chosen) state

def extremumAt (kind : ExtremumKind) (key : Lists.Value → Meaning Lists.Value) (input : ExtremumInput) :
    Meaning Lists.Value := do
  let (guard, cursor) ← acquireExtremum kind input
  fun state => restoreIterators state.iterators (scanExtremum kind key extremumBudget cursor none (enterIterator state guard))

/-- The primitive builtin interpreter can use the identity key but has no
body interpreter. Ordinary reached calls use the keyed dispatcher. -/
def extremumCall (kind : ExtremumKind) (actual : Actual) : Meaning Lists.Value :=
  match unpackExtremum kind actual with
  | .error error => throw error
  | .ok (input, none) => extremumAt kind pure input
  | .ok (_, some _) => throw (.extremumKeyUnsupported kind)

end Silmaril.Languages.Starlark.Functions.Builtins
