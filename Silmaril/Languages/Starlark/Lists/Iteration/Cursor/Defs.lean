module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- An acquired collection snapshot, arithmetic range, or immutable string element view. -/
inductive Cursor where
  | items (remaining : List Value)
  | dictKeys (remaining : List Entry)
  | range (current step : Int) (remaining : Nat)
  | stringElems (bytes : Array UInt8) (offset : Nat)
  | stringElemOrds (bytes : Array UInt8) (offset : Nat)

def Cursor.ofRange (span : RangeValue) : Cursor :=
  .range span.start span.step span.length

def Cursor.remaining : Cursor → Nat
  | .items values => values.length
  | .dictKeys rows => rows.length
  | .range _ _ count => count
  | .stringElems bytes offset | .stringElemOrds bytes offset => bytes.size - offset

/-- Test exhaustion without a cursor step or walking a list suffix. -/
def Cursor.exhausted : Cursor → Bool
  | .items values => values.isEmpty
  | .dictKeys rows => rows.isEmpty
  | .range _ _ count => count == 0
  | .stringElems bytes offset | .stringElemOrds bytes offset => bytes.size ≤ offset

def Cursor.advance : Cursor → Option (Value × Cursor)
  | .items [] | .dictKeys [] | .range _ _ 0 => none
  | .items (value :: rest) => some (value, .items rest)
  | .dictKeys (row :: rest) => some (row.key, .dictKeys rest)
  | .range current step (count + 1) =>
    some (.scalar (.int current), .range (current + step) step count)
  | .stringElems bytes offset =>
    if inBounds : offset < bytes.size then
      some (Value.ofStringBytes #[bytes[offset]'inBounds], .stringElems bytes (offset + 1))
    else none
  | .stringElemOrds bytes offset =>
    if inBounds : offset < bytes.size then
      some (byteOrdinal (bytes[offset]'inBounds), .stringElemOrds bytes (offset + 1))
    else none

theorem Cursor.advance_remaining {cursor next : Cursor} {value : Value}
    (step : cursor.advance = some (value, next)) : next.remaining + 1 = cursor.remaining := by
  cases cursor with
  | items values => cases values <;> simp [Cursor.advance] at step <;> simp [← step.2, Cursor.remaining]
  | dictKeys rows => cases rows <;> simp [Cursor.advance] at step <;> simp [← step.2, Cursor.remaining]
  | range current stride count => cases count <;> simp [Cursor.advance] at step <;> simp [← step.2, Cursor.remaining]
  | stringElems bytes offset | stringElemOrds bytes offset =>
    by_cases inBounds : offset < bytes.size
    · simp [Cursor.advance, inBounds] at step
      rw [← step.2]
      simp only [Cursor.remaining]
      omega
    · simp [Cursor.advance, inBounds] at step

theorem Cursor.advance_decreases {cursor next : Cursor} {value : Value}
    (step : cursor.advance = some (value, next)) : next.remaining < cursor.remaining :=
  Cursor.advance_remaining step ▸ Nat.lt_succ_self _

/-- Collect the cursor in yield order for operations that materialize an iterable. -/
def Cursor.collect (cursor : Cursor) : List Value := go cursor []
where
  go (cursor : Cursor) (reversed : List Value) : List Value :=
    match _step : cursor.advance with
    | none => reversed.reverse
    | some (value, rest) => go rest (value :: reversed)
  termination_by cursor.remaining
  decreasing_by exact Cursor.advance_decreases _step

end Silmaril.Languages.Starlark.Lists.Iteration
