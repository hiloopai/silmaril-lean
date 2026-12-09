module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringReplace.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

inductive NonemptyReplacementSites (source old : ByteArray) : Option Nat → Nat → List Nat → Prop where
  | exhausted {offset : Nat} : NonemptyReplacementSites source old (some 0) offset []
  | pastEnd {budget : Option Nat} {offset : Nat} : budget ≠ some 0 → source.size < offset + old.size →
      NonemptyReplacementSites source old budget offset []
  | skipped {budget : Option Nat} {offset : Nat} {sites : List Nat} :
      budget ≠ some 0 → offset + old.size ≤ source.size →
      ¬ ByteOccurrence source old offset →
      NonemptyReplacementSites source old budget (offset + 1) sites →
      NonemptyReplacementSites source old budget offset sites
  | selected {budget : Option Nat} {offset : Nat} {sites : List Nat} :
      budget ≠ some 0 → ByteOccurrence source old offset →
      NonemptyReplacementSites source old (budget.map (· - 1)) (offset + old.size) sites →
      NonemptyReplacementSites source old budget offset (offset :: sites)

inductive InsertionSites : List Char → Option Nat → Nat → List Nat → Prop where
  | exhausted {chars : List Char} {offset : Nat} : InsertionSites chars (some 0) offset []
  | last {budget : Option Nat} {offset : Nat} : budget ≠ some 0 → InsertionSites [] budget offset [offset]
  | before {c : Char} {chars : List Char} {budget : Option Nat} {offset : Nat} {sites : List Nat} :
      budget ≠ some 0 → InsertionSites chars (budget.map (· - 1)) (offset + c.utf8Size) sites →
      InsertionSites (c :: chars) budget offset (offset :: sites)

inductive ReplacementSites (source old : String) (count : Int) : List Nat → Prop where
  | nonempty {sites : List Nat} : old ≠ "" →
      NonemptyReplacementSites source.toUTF8 old.toUTF8 (replacementBudget count) 0 sites →
      ReplacementSites source old count sites
  | emptyNeedle {sites : List Nat} : old = "" →
      InsertionSites source.toList (replacementBudget count) 0 sites →
      ReplacementSites source old count sites

/-- Each selected match is replaced between the original intervening spans. -/
inductive ReplacementBytes (source new : ByteArray) (oldWidth : Nat) :
    Nat → List Nat → ByteArray → Prop where
  | tail {cursor : Nat} : ReplacementBytes source new oldWidth cursor [] (source.extract cursor source.size)
  | splice {cursor offset : Nat} {sites : List Nat} {remaining : ByteArray} :
      ReplacementBytes source new oldWidth (offset + oldWidth) sites remaining →
      ReplacementBytes source new oldWidth cursor (offset :: sites)
        ((source.extract cursor offset ++ new) ++ remaining)

inductive StringReplaceResults (source old new : String) (count : Int) : Except Error Lists.Value → Prop where
  | unchanged : count = 0 ∨ old = new → StringReplaceResults source old new count (.ok (.string source))
  | miss : count ≠ 0 → old ≠ new → ReplacementSites source old count [] →
      StringReplaceResults source old new count (.ok (.string source))
  | tooLarge {sites : List Nat} {bytes : ByteArray} :
      count ≠ 0 → old ≠ new → sites ≠ [] → ReplacementSites source old count sites →
      ReplacementBytes source.toUTF8 new.toUTF8 old.toUTF8.size 0 sites bytes →
      sequenceSizeLimit < bytes.size →
      StringReplaceResults source old new count (.error (.sequenceSizeLimit bytes.size))
  | replaced {sites : List Nat} {result : String} :
      count ≠ 0 → old ≠ new → sites ≠ [] → ReplacementSites source old count sites →
      ReplacementBytes source.toUTF8 new.toUTF8 old.toUTF8.size 0 sites result.toUTF8 →
      result.toUTF8.size ≤ sequenceSizeLimit →
      StringReplaceResults source old new count (.ok (.string result))

inductive ReplaceCounts : Option Lists.Value → Except Error Int → Prop where
  | omitted : ReplaceCounts none (.ok (-1))
  | wrongType {value : Lists.Value} : (∀ n, value ≠ .scalar (.int n)) →
      ReplaceCounts (some value) (.error (.stringReplaceCountType value))
  | overflow {n : Int} : ¬ (-9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) →
      ReplaceCounts (some (.scalar (.int n))) (.error (.stringReplaceCountOverflow n))
  | integer {n : Int} : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 →
      ReplaceCounts (some (.scalar (.int n))) (.ok n)

inductive StringReplaceQueries (source : String) :
    Lists.Value → Lists.Value → Option Lists.Value → Except Error Lists.Value → Prop where
  | oldType {old new : Lists.Value} {count : Option Lists.Value} :
      (∀ text, old ≠ .string text) →
      StringReplaceQueries source old new count (.error (.stringReplaceArgumentType true old))
  | newType {old : String} {new : Lists.Value} {count : Option Lists.Value} :
      (∀ text, new ≠ .string text) →
      StringReplaceQueries source (.string old) new count (.error (.stringReplaceArgumentType false new))
  | countError {old new : String} {count : Option Lists.Value} {error : Error} :
      ReplaceCounts count (.error error) →
      StringReplaceQueries source (.string old) (.string new) count (.error error)
  | checked {old new : String} {count : Option Lists.Value} {limit : Int} {out : Except Error Lists.Value} :
      ReplaceCounts count (.ok limit) → StringReplaceResults source old new limit out →
      StringReplaceQueries source (.string old) (.string new) count out

/-- Replacement preserves the full state reached by call preparation. -/
inductive StringReplaces (state : State) (source : String) (old new : Lists.Value)
    (count : Option Lists.Value) : Outcome Lists.Value → Prop where
  | checked {out : Except Error Lists.Value} : StringReplaceQueries source old new count out →
      StringReplaces state source old new count (fromExcept out state)

end Silmaril.Languages.Starlark.Functions.Builtins
