module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringJoin.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator)

/-- Read each string's bytes in yield order and stop at the first wrong type. -/
inductive JoinPieces : Cursor → Except Error (List (Array UInt8)) → Prop where
  | done {cursor : Cursor} : cursor.advance = none → JoinPieces cursor (.ok [])
  | badType {cursor rest : Cursor} {value : Lists.Value} :
      cursor.advance = some (value, rest) → value.stringBytes? = none →
      JoinPieces cursor (.error (.stringJoinElementType value))
  | part {cursor rest : Cursor} {value : Lists.Value} {bytes : Array UInt8}
      {out : Except Error (List (Array UInt8))} :
      cursor.advance = some (value, rest) → value.stringBytes? = some bytes → JoinPieces rest out →
      JoinPieces cursor (out.map (bytes :: ·))

/-- The specification intercalates the byte lists and tests the length of the
result, without committing to an array assembly or size calculation. -/
inductive JoinResults (separator : Array UInt8) (cursor : Cursor) : Except Error Lists.Value → Prop where
  | elementError {error : Error} : JoinPieces cursor (.error error) → JoinResults separator cursor (.error error)
  | tooLarge {pieces : List (Array UInt8)} {bytes : List UInt8} : JoinPieces cursor (.ok pieces) →
      separator.toList.intercalate (pieces.map Array.toList) = bytes →
      sequenceSizeLimit < bytes.length →
      JoinResults separator cursor (.error (.sequenceSizeLimit bytes.length))
  | joined {pieces : List (Array UInt8)} {bytes : List UInt8} : JoinPieces cursor (.ok pieces) →
      separator.toList.intercalate (pieces.map Array.toList) = bytes →
      bytes.length ≤ sequenceSizeLimit →
      JoinResults separator cursor (.ok (Lists.Value.ofStringBytes bytes.toArray))

/-- A cursor exit yields the state before installing its own guard.
The immutable result needs no language heap cell. -/
inductive StringJoins (state : State) (separator : Array UInt8) (source : Lists.Value) :
    Outcome Lists.Value → Prop where
  | notIterable {reached : State} : acquireIterator source state = .error .notIterable reached →
      StringJoins state separator source (.error (.builtinType (.stringJoin separator) source) reached)
  | readError {error : Error} {reached : State} : acquireIterator source state = .error error reached →
      error ≠ .notIterable → StringJoins state separator source (.error error reached)
  | cursor {guard : Option Address} {cursor : Cursor} {reached : State} {result : Except Error Lists.Value} :
      acquireIterator source state = .ok (guard, cursor) reached → JoinResults separator cursor result →
      StringJoins state separator source
        (match result with
         | .ok value => .ok value reached
         | .error error => .error error reached)

end Silmaril.Languages.Starlark.Functions.Builtins
