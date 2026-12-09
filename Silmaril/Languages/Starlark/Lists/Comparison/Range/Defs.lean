module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.RangeValue

/-- Compare the two lengths and, as needed, the first element and stride.
The exclusive stop matters only through length. No cursor is traversed. -/
def sequenceEquals (left right : RangeValue) : Bool :=
  let n := left.length
  n == right.length && (n == 0 || (left.start == right.start && (n == 1 || left.step == right.step)))

/-- The same finite sequence of integers, stated without choosing a
particular executable equality test. -/
def SameSequence (left right : RangeValue) : Prop :=
  left.length = right.length ∧
    ∀ i : Nat, i < left.length → left.atOffset i = right.atOffset i

end Silmaril.Languages.Starlark.Lists.RangeValue
