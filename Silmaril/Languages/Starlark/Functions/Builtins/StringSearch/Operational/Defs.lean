module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Defs
public import Silmaril.Languages.Starlark.Lists.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- The empty needle occurs at every boundary, including the end of the window. -/
def ByteOccurrence (window needle : ByteArray) (offset : Nat) : Prop :=
  offset + needle.size ≤ window.size ∧ needle.data.toList <+: window.data.toList.drop offset

/-- A hit selects the extremal occurrence in the requested direction.
A miss means that no byte offset in the window fits and matches. -/
inductive ByteSearches (reverse : Bool) (window needle : ByteArray) : Option Nat → Prop where
  | hit {offset : Nat} : ByteOccurrence window needle offset →
      (∀ other, (if reverse then offset < other else other < offset) →
        ¬ ByteOccurrence window needle other) →
      ByteSearches reverse window needle (some offset)
  | miss : (∀ offset, ¬ ByteOccurrence window needle offset) →
      ByteSearches reverse window needle none

/-- Advance one byte on a miss and skip the full needle on a match. -/
inductive NonemptyByteCounts (window needle : ByteArray) : Nat → Nat → Prop where
  | done {offset : Nat} : window.size < offset + needle.size →
      NonemptyByteCounts window needle offset 0
  | skipped {offset total : Nat} : offset + needle.size ≤ window.size →
      ¬ ByteOccurrence window needle offset →
      NonemptyByteCounts window needle (offset + 1) total →
      NonemptyByteCounts window needle offset total
  | matched {offset total : Nat} : ByteOccurrence window needle offset →
      NonemptyByteCounts window needle (offset + needle.size) total →
      NonemptyByteCounts window needle offset (total + 1)

/-- A valid encoded scalar consumes its full width. Any reached byte without
such a prefix consumes one byte and contributes one to the rune count. -/
inductive UTF8RuneCounts (window : ByteArray) : Nat → Nat → Prop where
  | done {offset : Nat} : window.size ≤ offset → UTF8RuneCounts window offset 0
  | scalar {offset total : Nat} {c : Char} {rest : ByteArray} :
      window.extract offset window.size = (String.utf8EncodeChar c).toByteArray ++ rest →
      UTF8RuneCounts window (offset + c.utf8Size) total →
      UTF8RuneCounts window offset (total + 1)
  | malformed {offset total : Nat} : offset < window.size →
      (∀ c rest, window.extract offset window.size ≠ (String.utf8EncodeChar c).toByteArray ++ rest) →
      UTF8RuneCounts window (offset + 1) total →
      UTF8RuneCounts window offset (total + 1)

inductive ByteCounts (window needle : ByteArray) : Nat → Prop where
  | nonempty {total : Nat} : 0 < needle.size →
      NonemptyByteCounts window needle 0 total → ByteCounts window needle total
  | emptyNeedle {total : Nat} : needle.size = 0 →
      UTF8RuneCounts window 0 total → ByteCounts window needle (total + 1)

abbrev StringSearchBounds (kind : StringSearch) (start : Bool) (length : Nat) :
    Option Lists.Value → Except Error Nat → Prop :=
  WindowBounds (.stringSearchBoundType kind start) (.stringSearchBoundOverflow kind start)
    length (if start then 0 else length)

inductive StringSearchQueries (kind : StringSearch) (receiver : String) :
    Lists.Value → Option Lists.Value → Option Lists.Value → Except Error Int → Prop where
  | needleError {needle : Lists.Value} {start stop : Option Lists.Value} :
      (∀ text, needle ≠ .string text) →
      StringSearchQueries kind receiver needle start stop (.error (.stringSearchNeedleType kind needle))
  | startError {needle : String} {start stop : Option Lists.Value} {error : Error} :
      StringSearchBounds kind true receiver.toUTF8.size start (.error error) →
      StringSearchQueries kind receiver (.string needle) start stop (.error error)
  | endError {needle : String} {start stop : Option Lists.Value} {first : Nat} {error : Error} :
      StringSearchBounds kind true receiver.toUTF8.size start (.ok first) →
      StringSearchBounds kind false receiver.toUTF8.size stop (.error error) →
      StringSearchQueries kind receiver (.string needle) start stop (.error error)
  | hit {needle : String} {start stop : Option Lists.Value} {first last offset : Nat} :
      kind ≠ .count →
      StringSearchBounds kind true receiver.toUTF8.size start (.ok first) →
      StringSearchBounds kind false receiver.toUTF8.size stop (.ok last) →
      ByteSearches kind.reverse (receiver.toUTF8.extract first last) needle.toUTF8 (some offset) →
      StringSearchQueries kind receiver (.string needle) start stop (.ok (Int.ofNat (first + offset)))
  | miss {needle : String} {start stop : Option Lists.Value} {first last : Nat} :
      kind ≠ .count →
      StringSearchBounds kind true receiver.toUTF8.size start (.ok first) →
      StringSearchBounds kind false receiver.toUTF8.size stop (.ok last) →
      ByteSearches kind.reverse (receiver.toUTF8.extract first last) needle.toUTF8 none →
      kind.requiresMatch = false →
      StringSearchQueries kind receiver (.string needle) start stop (.ok (-1))
  | absent {needle : String} {start stop : Option Lists.Value} {first last : Nat} :
      kind ≠ .count →
      StringSearchBounds kind true receiver.toUTF8.size start (.ok first) →
      StringSearchBounds kind false receiver.toUTF8.size stop (.ok last) →
      ByteSearches kind.reverse (receiver.toUTF8.extract first last) needle.toUTF8 none →
      kind.requiresMatch = true →
      StringSearchQueries kind receiver (.string needle) start stop (.error (.substringNotFound kind))

  | counted {needle : String} {start stop : Option Lists.Value} {first last total : Nat} :
      kind = .count →
      StringSearchBounds kind true receiver.toUTF8.size start (.ok first) →
      StringSearchBounds kind false receiver.toUTF8.size stop (.ok last) →
      ByteCounts (receiver.toUTF8.extract first last) needle.toUTF8 total →
      StringSearchQueries kind receiver (.string needle) start stop (.ok (Int.ofNat total))

/-- The result and errors preserve the entire reached call state. -/
inductive StringSearches (state : State) (kind : StringSearch) (receiver : String)
    (needle : Lists.Value) (start stop : Option Lists.Value) : Outcome Lists.Value → Prop where
  | checked {out : Except Error Int} : StringSearchQueries kind receiver needle start stop out →
      StringSearches state kind receiver needle start stop
        (fromExcept (out.map fun offset => .scalar (.int offset)) state)

end Silmaril.Languages.Starlark.Functions.Builtins
