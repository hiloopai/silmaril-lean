module

public import Silmaril.Formats.IonTimestamp.Defs
public import Silmaril.Formats.IonTimestamp.Grammar
public import Silmaril.Numeric.DecimalText

/-! # Ion text timestamp literals

The exact parser starts at the first character of a bare literal. The prefix
parser additionally accepts an Ion numeric stopper and leaves it unconsumed.
-/

@[expose] public section

namespace Silmaril.Formats.IonTimestamp.Text

inductive Literal where
  | null
  | timestamp (localFields : Fields)
  deriving DecidableEq, Repr

namespace Internal

def digitsValue (digits : List Char) : Nat :=
  Numeric.DecimalText.digitsValue digits

def digits (count : Nat) : Grammar Char Nat := do
  let chars ← .take count
  Grammar.require (chars.all Char.isDigit)
  return digitsValue chars

def literal (chars : List Char) : Grammar Char Unit := do
  let input ← .take chars.length
  Grammar.require (input == chars)

def character (c : Char) : Grammar Char Unit := do
  let actual ← .token
  Grammar.require (actual == c)

def offset : Grammar Char Offset := do
  let sign ← .token
  if sign == 'Z' then return .known 0
  Grammar.require (sign == '+' || sign == '-')
  let hours ← digits 2
  character ':'
  let minutes ← digits 2
  Grammar.require (hours < 24 && minutes < 60)
  let magnitude : Int := 60 * hours + minutes
  if sign == '-' then
    return if magnitude == 0 then .unknown else .known (-magnitude)
  else
    return .known magnitude

def clock (date : Day) : Grammar Char Detail := do
  let hour ← digits 2
  character ':'
  let minute ← digits 2
  if (← .peek) != some ':' then
    return .minute ⟨date, hour, minute, ← offset⟩
  character ':'
  let seconds ← digits 2
  if (← .peek) != some '.' then
    return .second ⟨date, hour, minute, ← offset⟩ seconds
  character '.'
  let fraction ← .span Char.isDigit
  Grammar.require (!fraction.isEmpty)
  return .fraction ⟨date, hour, minute, ← offset⟩ seconds
    ⟨digitsValue fraction, fraction.length⟩

end Internal

open Silmaril.Formats.IonTimestamp.Text.Internal

/-- The standalone timestamp production. Its result contains the local clock
fields and the exact fractional decimal precision. -/
def grammar : Grammar Char Literal := do
  if (← .peek) == some 'n' then
    literal "null.timestamp".toList
    return .null
  let year ← digits 4
  if (← .peek) == some 'T' then
    character 'T'
    return .timestamp ⟨year, .year⟩
  character '-'
  let month ← digits 2
  if (← .peek) == some 'T' then
    character 'T'
    return .timestamp ⟨year, .month month⟩
  character '-'
  let day ← digits 2
  let date : Day := ⟨month, day⟩
  if (← .peek) == some 'T' then
    character 'T'
    if ((← .peek).any Char.isDigit) then
      return .timestamp ⟨year, ← clock date⟩
  return .timestamp ⟨year, .day date⟩

/-- Punctuation or whitespace that terminates a numeric token in Ion text.
EOF also terminates the token. -/
def stops (suffix : List Char) : Bool :=
  suffix.head?.all fun c => "{}[](),\"' \t\n\r\x0b\x0c".contains c

def Literal.interpret? : Literal → Option Value
  | .null => some .null
  | .timestamp fields => (Timestamp.ofLocal? fields).map .timestamp

def parsePrefix? (input : List Char) : Option (Value × List Char) :=
  (grammar.run input).bind fun (raw, rest) =>
    if !stops rest then none else raw.interpret?.map (·, rest)

def parse? (input : String) : Option Value :=
  (grammar.exact input.toList).bind Literal.interpret?

def Literal.Denotes : Literal → Value → Prop
  | .null, .null => True
  | .timestamp fields, .timestamp stamp => stamp.FromLocal fields
  | _, _ => False

/-- Declarative text parse with an explicit suffix and independent calendar
validation and local-to-UTC interpretation. -/
def Parses (input : List Char) (value : Value) (rest : List Char) : Prop :=
  ∃ raw, grammar.Matches input raw rest ∧ stops rest = true ∧ raw.Denotes value

end Silmaril.Formats.IonTimestamp.Text
