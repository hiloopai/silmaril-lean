module

public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- Visit at most `fuel` yields in order and return the unvisited cursor.
At zero fuel do not ask it for another item (even to discover exhaustion). -/
def SequentialCursor.boundedPrefix (fuel : Nat) (cursor : SequentialCursor) : List Value × SequentialCursor :=
  go fuel cursor []
where
  go : Nat → SequentialCursor → List Value → List Value × SequentialCursor
    | 0, cursor, reversed => (reversed.reverse, cursor)
    | fuel + 1, cursor, reversed =>
      match cursor.advance with
      | none => (reversed.reverse, cursor)
      | some (item, rest) => go fuel rest (item :: reversed)

/-- The evidence records the exact reached prefix and leaves the tail
position explicit, without any premise about its length. -/
inductive BoundedPrefix : Nat → SequentialCursor → List Value → SequentialCursor → Prop where
  | limit (cursor : SequentialCursor) : BoundedPrefix 0 cursor [] cursor
  | ended {fuel : Nat} {cursor : SequentialCursor} : SequentialSteps cursor none →
      BoundedPrefix (fuel + 1) cursor [] cursor
  | next {fuel : Nat} {cursor rest tail : SequentialCursor} {item : Value} {values : List Value} :
      SequentialSteps cursor (some (item, rest)) → BoundedPrefix fuel rest values tail →
      BoundedPrefix (fuel + 1) cursor (item :: values) tail

end Silmaril.Languages.Starlark.Lists.Iteration
