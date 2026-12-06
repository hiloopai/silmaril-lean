module

/-! Arithmetic state for stock range traversal. Advancing never builds a
collection and takes one step independently of the remaining cardinality. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Iterator

structure RangeCursor where
  current : Int
  stop : Int
  step : Int
  deriving DecidableEq, Repr

/-- A zero stride is not a constructor result. An exhausted cursor has no
successor, including on repeated advances. -/
def RangeCursor.advance (cursor : RangeCursor) : Option (Int × RangeCursor) :=
  if (0 < cursor.step ∧ cursor.current < cursor.stop) ∨
     (cursor.step < 0 ∧ cursor.stop < cursor.current) then
    some (cursor.current, { cursor with current := cursor.current + cursor.step })
  else none

/-- Only an explicit materializing consumer may request this bounded result.
Exceeding the bound refuses rather than returning a truncated list. -/
def RangeCursor.collect (cursor : RangeCursor) : Nat → Option (List Int)
  | 0 => if cursor.advance.isNone then some [] else none
  | fuel + 1 => match cursor.advance with
    | none => some []
    | some (item, rest) => (rest.collect fuel).map (item :: ·)

end Silmaril.Languages.Python.Core.Closure.Iterator
