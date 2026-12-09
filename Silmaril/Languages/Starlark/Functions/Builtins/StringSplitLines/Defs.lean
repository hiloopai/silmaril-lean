module

public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Scan the pinned Go line delimiter. The accumulator for the current
line is reversed, as is the accumulator for completed lines. -/
def collectLines (keepEnds : Bool) (current : List Char) (seen : List (List Char)) :
    List Char → List (List Char)
  | [] => if current.isEmpty then seen.reverse else (current.reverse :: seen).reverse
  | c :: rest =>
    if c = '\n' then
      let line := if keepEnds then ('\n' :: current).reverse else current.reverse
      collectLines keepEnds [] (line :: seen) rest
    else
      collectLines keepEnds (c :: current) seen rest

def checkedLineEnds : Option Lists.Value → Except Error Bool
  | none => .ok false
  | some (.scalar (.bool keepEnds)) => .ok keepEnds
  | some value => .error (.stringSplitLinesKeepEndsType value)

def stringSplitLinesQuery (text : String) (keepEnds : Option Lists.Value) :
    Except Error (List Lists.Value) := do
  let keep ← checkedLineEnds keepEnds
  let lines := collectLines keep [] [] text.toList
  checkSequenceSize lines.length
  return lines.map fun line => .string (String.ofList line)

def stringSplitLinesAt (text : String) (keepEnds : Option Lists.Value) : Meaning Lists.Value :=
  fromExcept (stringSplitLinesQuery text keepEnds) >>= allocate

end Silmaril.Languages.Starlark.Functions.Builtins
