module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplitLines.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- A reached LF emits a line even when its payload is empty. End of
input only emits a remaining nonempty payload. -/
inductive LineFields (keepEnds : Bool) : List Char → List Char → List (List Char) → Prop where
  | done : LineFields keepEnds [] [] []
  | last {current : List Char} : current ≠ [] → LineFields keepEnds current [] [current]
  | character {c : Char} {current rest : List Char} {lines : List (List Char)} :
      c ≠ '\n' → LineFields keepEnds (current ++ [c]) rest lines →
      LineFields keepEnds current (c :: rest) lines
  | delimiter {current rest : List Char} {lines : List (List Char)} :
      LineFields keepEnds [] rest lines →
      LineFields keepEnds current ('\n' :: rest)
        ((if keepEnds then current ++ ['\n'] else current) :: lines)

inductive LineEnds : Option Lists.Value → Except Error Bool → Prop where
  | omitted : LineEnds none (.ok false)
  | boolean {keepEnds : Bool} : LineEnds (some (.scalar (.bool keepEnds))) (.ok keepEnds)
  | badType {value : Lists.Value} : (∀ b, value ≠ .scalar (.bool b)) →
      LineEnds (some value) (.error (.stringSplitLinesKeepEndsType value))

/-- Type and size errors keep the reached store. Success adds one fresh,
unfrozen list cell whose fields are immutable UTF-8 strings. -/
inductive StringSplitLines (state : State) (text : String) (keepEnds : Option Lists.Value) :
    Outcome Lists.Value → Prop where
  | badKeepEnds {error : Error} : LineEnds keepEnds (.error error) →
      StringSplitLines state text keepEnds (.error error state)
  | tooLarge {keep : Bool} {lines : List (List Char)} : LineEnds keepEnds (.ok keep) →
      LineFields keep [] text.toList lines → sequenceSizeLimit < lines.length →
      StringSplitLines state text keepEnds (.error (.sequenceSizeLimit lines.length) state)
  | fresh {keep : Bool} {lines : List (List Char)} : LineEnds keepEnds (.ok keep) →
      LineFields keep [] text.toList lines → lines.length ≤ sequenceSizeLimit →
      StringSplitLines state text keepEnds (.ok (.list state.heap.size)
        { state with heap := state.heap.push ⟨.list (lines.map fun line => .string (String.ofList line)), false⟩ })

end Silmaril.Languages.Starlark.Functions.Builtins
