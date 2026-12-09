module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplit.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringReplace.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- The field under construction is in encounter order. The suffix starting
at a reached space stays in the remainder when the limit is exhausted. -/
inductive SpaceFields : Option Nat → List Char → List Char → List (List Char) → Prop where
  | done {budget : Option Nat} : SpaceFields budget [] [] []
  | last {budget : Option Nat} {current : List Char} : current ≠ [] →
      SpaceFields budget current [] [current]
  | leading {budget : Option Nat} {c : Char} {rest : List Char} {fields : List (List Char)} :
      IsSplitSpace c → SpaceFields budget [] rest fields → SpaceFields budget [] (c :: rest) fields
  | character {budget : Option Nat} {c : Char} {current rest : List Char} {fields : List (List Char)} :
      ¬ IsSplitSpace c → SpaceFields budget (current ++ [c]) rest fields →
      SpaceFields budget current (c :: rest) fields
  | separated {budget : Option Nat} {c : Char} {current rest : List Char} {fields : List (List Char)} :
      IsSplitSpace c → current ≠ [] → budget ≠ some 0 →
      SpaceFields (budget.map (· - 1)) [] rest fields →
      SpaceFields budget current (c :: rest) (current :: fields)
  | remainder {c : Char} {current rest : List Char} :
      IsSplitSpace c → current ≠ [] → SpaceFields (some 0) current (c :: rest) [current ++ c :: rest]

inductive SplitByteFields (source : ByteArray) (width : Nat) : Nat → List Nat → List ByteArray → Prop where
  | last {cursor : Nat} : SplitByteFields source width cursor [] [source.extract cursor source.size]
  | field {cursor offset : Nat} {sites : List Nat} {rest : List ByteArray} :
      SplitByteFields source width (offset + width) sites rest →
      SplitByteFields source width cursor (offset :: sites) (source.extract cursor offset :: rest)

inductive SplitContents (kind : StringSplit) (text : String) (count : Int) :
    Option String → List String → Prop where
  | whitespaceLeft {fields : List (List Char)} : kind = .left →
      SpaceFields (replacementBudget count) [] text.toList fields →
      SplitContents kind text count none (fields.map String.ofList)
  | whitespaceRight {fields : List (List Char)} : kind = .right →
      SpaceFields (replacementBudget count) [] text.toList.reverse fields →
      SplitContents kind text count none (fields.reverse.map (String.ofList ∘ List.reverse))
  | explicit {sep : String} {sites : List Nat} {fields : List String} : sep ≠ "" →
      ReplacementSites text sep (if kind = .left then count else -1) sites →
      SplitByteFields text.toUTF8 sep.toUTF8.size 0 (retainSplitSites kind count sites)
        (fields.map String.toUTF8) →
      SplitContents kind text count (some sep) fields

inductive SplitResults (kind : StringSplit) (text : String) (sep : Option String)
    (count : Int) : Except Error (List Lists.Value) → Prop where
  | capacity : splitCapacityOverflows kind sep count →
      SplitResults kind text sep count (.error .splitWhitespaceCapacityOverflow)
  | tooLarge {fields : List String} : ¬ splitCapacityOverflows kind sep count →
      SplitContents kind text count sep fields → sequenceSizeLimit < fields.length →
      SplitResults kind text sep count (.error (.sequenceSizeLimit fields.length))
  | fields {fields : List String} : ¬ splitCapacityOverflows kind sep count →
      SplitContents kind text count sep fields → fields.length ≤ sequenceSizeLimit →
      SplitResults kind text sep count (.ok (fields.map Lists.Value.string))

inductive SplitCounts : Option Lists.Value → Except Error Int → Prop where
  | omitted : SplitCounts none (.ok (-1))
  | badType {value : Lists.Value} : (∀ n, value ≠ .scalar (.int n)) →
      SplitCounts (some value) (.error (.stringSplitCountType value))
  | overflow {n : Int} : ¬ (-9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) →
      SplitCounts (some (.scalar (.int n))) (.error (.stringSplitCountOverflow n))
  | integer {n : Int} : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 →
      SplitCounts (some (.scalar (.int n))) (.ok n)

inductive SplitSeparators : Option Lists.Value → Except Error (Option String) → Prop where
  | omitted : SplitSeparators none (.ok none)
  | noneValue : SplitSeparators (some (.scalar .none)) (.ok none)
  | empty : SplitSeparators (some (.string "")) (.error .emptySplitSeparator)
  | explicit {sep : String} : sep ≠ "" → SplitSeparators (some (.string sep)) (.ok (some sep))
  | badType {value : Lists.Value} : value ≠ .scalar .none → (∀ sep, value ≠ .string sep) →
      SplitSeparators (some value) (.error (.stringSplitSeparatorType value))

inductive StringSplitQueries (kind : StringSplit) (text : String) (sep count : Option Lists.Value) :
    Except Error (List Lists.Value) → Prop where
  | countError {error : Error} : SplitCounts count (.error error) →
      StringSplitQueries kind text sep count (.error error)
  | separatorError {n : Int} {error : Error} : SplitCounts count (.ok n) →
      SplitSeparators sep (.error error) → StringSplitQueries kind text sep count (.error error)
  | checked {n : Int} {separator : Option String} {out : Except Error (List Lists.Value)} :
      SplitCounts count (.ok n) → SplitSeparators sep (.ok separator) → SplitResults kind text separator n out →
      StringSplitQueries kind text sep count out

/-- On success the returned list is fresh. Errors preserve the reached store. -/
inductive StringSplits (state : State) (kind : StringSplit) (text : String) (sep count : Option Lists.Value) :
    Outcome Lists.Value → Prop where
  | failed {error : Error} : StringSplitQueries kind text sep count (.error error) →
      StringSplits state kind text sep count (.error error state)
  | fresh {fields : List Lists.Value} : StringSplitQueries kind text sep count (.ok fields) →
      StringSplits state kind text sep count (.ok (.list state.heap.size)
        { state with heap := state.heap.push ⟨.list fields, false⟩ })

end Silmaril.Languages.Starlark.Functions.Builtins
