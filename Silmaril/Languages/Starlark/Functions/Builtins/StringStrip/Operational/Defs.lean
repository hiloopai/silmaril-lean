module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringStrip.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Remove the leading run and commit to the remainder at the first nonmember. -/
inductive ScalarTrims (removable : Char → Prop) : List Char → List Char → Prop where
  | empty : ScalarTrims removable [] []
  | stop {c : Char} {rest : List Char} : ¬ removable c →
      ScalarTrims removable (c :: rest) (c :: rest)
  | discard {c : Char} {rest result : List Char} : removable c → ScalarTrims removable rest result →
      ScalarTrims removable (c :: rest) result

inductive StrippedChars (removable : Char → Prop) : StringStrip → List Char → List Char → Prop where
  | left {chars result : List Char} : ScalarTrims removable chars result →
      StrippedChars removable .left chars result
  | right {chars result : List Char} : ScalarTrims removable chars.reverse result →
      StrippedChars removable .right chars result.reverse
  | both {chars leading result : List Char} : ScalarTrims removable chars leading →
      ScalarTrims removable leading.reverse result →
      StrippedChars removable .both chars result.reverse

/-- The result is an ordinary immutable string and preserves the store at dispatch. -/
inductive StringStrips (state : State) (kind : StringStrip) (receiver : String) :
    Option Lists.Value → Outcome Lists.Value → Prop where
  | omitted {result : List Char} : StrippedChars IsSplitSpace kind receiver.toList result →
      StringStrips state kind receiver none (.ok (.string (String.ofList result)) state)
  | emptyCutset {result : List Char} : StrippedChars IsSplitSpace kind receiver.toList result →
      StringStrips state kind receiver (some (.string "")) (.ok (.string (String.ofList result)) state)
  | explicit {cutset : String} {result : List Char} : cutset ≠ "" →
      StrippedChars (fun c => c ∈ cutset.toList) kind receiver.toList result →
      StringStrips state kind receiver (some (.string cutset)) (.ok (.string (String.ofList result)) state)
  | badType {value : Lists.Value} : (∀ cutset, value ≠ .string cutset) →
      StringStrips state kind receiver (some value) (.error (.stringStripCutsetType kind value) state)

end Silmaril.Languages.Starlark.Functions.Builtins
