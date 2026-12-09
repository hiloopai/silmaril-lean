module

public import Silmaril.Languages.Starlark.Binary64.Truncation.Defs
public import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Fragments.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists

open Functions.Builtins (FormatPiece FormatFragment renderFragment packFragments)

inductive PercentMode where
  | literal
  | percent
  | key (reversed : List UInt8)
  | named (value : Value)

def percentIntegerStyle : UInt8 → Option (Nat × Bool)
  | 100 | 105 => some (10, false)
  | 111 => some (8, false)
  | 120 => some (16, false)
  | 88 => some (16, true)
  | _ => none

def percentIntegerText (base : Nat) (upper : Bool) (number : Int) : String :=
  if base = 10 then toString number
  else
    let digits := Nat.toDigits base number.natAbs
    let digits := if upper then digits.map Char.toUpper else digits
    String.ofList (if number < 0 then '-' :: digits else digits)

def percentDecimalStyle : UInt8 → Option Bool
  | 102 => some false
  | 70 => some true
  | _ => none

def percentScientificStyle : UInt8 → Option Bool
  | 101 => some false
  | 69 => some true
  | _ => none

def percentGeneralStyle : UInt8 → Option Bool
  | 103 => some false
  | 71 => some true
  | _ => none

def percentFloatOverflowBits (number : Int) : UInt64 :=
  if number < 0 then 0xfff0000000000000 else 0x7ff0000000000000

/-- Go's AsFloat allows integer overflow to produce the signed infinity.
The arithmetic conversion retains its separate finite-only policy. -/
def percentFloatOperand (conversion : UInt8) : Value → Except Error UInt64
  | .scalar (.float bits) => .ok bits
  | .scalar (.int number) => .ok ((Binary64.intToFinite? number).getD (percentFloatOverflowBits number))
  | value => .error (.percentFloatType conversion value)

def percentFloat (conversion : UInt8) (upper : Bool) (value : Value) : Except Error FormatPiece :=
  (percentFloatOperand conversion value).map fun bits =>
    .bytes (Binary64.decimalFloatText upper bits).toUTF8.data

def percentScientific (conversion : UInt8) (upper : Bool) (value : Value) : Except Error FormatPiece :=
  (percentFloatOperand conversion value).map fun bits =>
    .bytes (Binary64.scientificFloatText upper bits).toUTF8.data

def percentGeneral (conversion : UInt8) (upper : Bool) (value : Value) : Except Error FormatPiece :=
  (percentFloatOperand conversion value).map fun bits =>
    .bytes (Binary64.generalFloatText upper bits).toUTF8.data

def percentTruncationError (conversion : UInt8) : Binary64.TruncationError → Error
  | .infinity => .percentFloatInfinity conversion
  | .nan => .percentFloatNaN conversion

def percentIntegerOperand (conversion : UInt8) : Value → Except Error Int
  | .scalar (.int number) => .ok number
  | .scalar (.float bits) => (Binary64.truncateInt bits).mapError (percentTruncationError conversion)
  | value => .error (.percentIntegerType conversion value)

def percentNumeric (conversion : UInt8) (value : Value) : Except Error FormatPiece :=
  match percentIntegerStyle conversion with
  | some (base, upper) =>
    (percentIntegerOperand conversion value).map fun number =>
      .bytes (percentIntegerText base upper number).toUTF8.data
  | none => .error (.percentUnknown conversion)

def percentCharacterPiece (c : Char) : FormatPiece :=
  .bytes (String.utf8EncodeChar c).toArray

/-- Go checks the Unicode code point range after integer conversion.
Its rune writer maps surrogate code points to U+FFFD. -/
def percentCharacterInt (number : Int) : Except Error FormatPiece :=
  if 0 ≤ number ∧ number ≤ 0x10FFFF then
    let c := if 0xD800 ≤ number ∧ number ≤ 0xDFFF then '�' else Char.ofNat number.toNat
    .ok (percentCharacterPiece c)
  else .error (.percentCharacterCode number)

/-- A string must be consumed by one decoding unit. Go consumes one byte
on malformed input and writes U+FFFD only when that byte is the whole string. -/
def percentCharacterBytes (bytes : ByteArray) : Except Error FormatPiece :=
  match bytes.utf8DecodeChar? 0 with
  | some c =>
    if c.utf8Size = bytes.size then .ok (percentCharacterPiece c)
    else .error .percentCharacterString
  | none =>
    if bytes.size = 1 then .ok (percentCharacterPiece '�')
    else .error .percentCharacterString

def percentCharacter (value : Value) : Except Error FormatPiece :=
  match value with
  | .scalar (.int number) => percentCharacterInt number
  | _ =>
    match value.stringBytes? with
    | some bytes => percentCharacterBytes ⟨bytes⟩
    | none => .error (.percentCharacterType value)

def percentConversion (heap : Heap) (conversion : UInt8) (value : Value) : Except Error FormatFragment :=
  if conversion = 115 then renderFragment heap false value
  else if conversion = 114 then renderFragment heap true value
  else if conversion = 37 then .ok (.piece (.byte 37))
  else if conversion = 99 then (percentCharacter value).map FormatFragment.piece
  else
    (match percentDecimalStyle conversion with
    | some upper => percentFloat conversion upper value
    | none =>
      match percentScientificStyle conversion with
      | some upper => percentScientific conversion upper value
      | none =>
        match percentGeneralStyle conversion with
        | some upper => percentGeneral conversion upper value
        | none => percentNumeric conversion value).map FormatFragment.piece

def percentArguments (heap : Heap) : Value → Except Error (List Value)
  | .tuple address => heap.tupleFields address
  | value => .ok [value]

def percentMapping : Value → Bool
  | .dict _ => true
  | _ => false

/-- Read the reached canonical dictionary. The field name is a Starlark
string with exactly the template bytes, including for a raw template. -/
def percentNamed (heap : Heap) (rhs : Value) (key : List UInt8) : Except Error Value :=
  match rhs with
  | .dict address =>
    match readDict address (Value.ofStringBytes key.toArray) { heap := heap } with
    | .ok value _ => .ok value
    | .error (.missingKey _) _ => .error (.percentMissingKey key)
    | .error error _ => .error error
  | _ => .error .percentMapping

abbrev PercentTransition := List Value × PercentMode × Option FormatFragment

/-- A completed named conversion advances the positional index, as in Go.
Adjacent percent bytes escape without advancing the index. -/
def advancePercent (heap : Heap) (rhs : Value) (args : List Value) (mode : PercentMode)
    (byte : UInt8) : Except Error PercentTransition :=
  match mode with
  | .literal =>
    if byte = 37 then .ok (args, .percent, none)
    else .ok (args, .literal, some (.piece (.byte byte)))
  | .percent =>
    if byte = 37 then .ok (args, .literal, some (.piece (.byte 37)))
    else if byte = 40 then .ok (args, .key [], none)
    else
      match args with
      | [] => .error .percentNotEnough
      | value :: rest => (fun piece => (rest, .literal, some piece)) <$> percentConversion heap byte value
  | .key reversed =>
    if byte = 41 then
      (fun value => (args, .named value, none)) <$> percentNamed heap rhs reversed.reverse
    else .ok (args, .key (byte :: reversed), none)
  | .named value =>
    (fun piece => (args.drop 1, .literal, some piece)) <$> percentConversion heap byte value

/-- In a trailing positional field, operand availability takes precedence
over the missing conversion byte. Mapping operands bypass the leftover check. -/
def finishPercent (rhs : Value) (args : List Value) : PercentMode → Except Error Unit
  | .literal => if args.isEmpty || percentMapping rhs then .ok () else .error .percentTooMany
  | .percent => .error (if args.isEmpty then .percentNotEnough else .percentIncomplete)
  | .key _ => .error .percentIncompleteKey
  | .named _ => .error .percentIncomplete

def scanPercent (heap : Heap) (rhs : Value) : List UInt8 → List Value → PercentMode →
    List FormatFragment → Except Error (List FormatFragment)
  | [], args, mode, reversed => (fun () => reversed.reverse) <$> finishPercent rhs args mode
  | byte :: rest, args, mode, reversed => do
    let (remaining, next, piece) ← advancePercent heap rhs args mode byte
    scanPercent heap rhs rest remaining next (match piece with | none => reversed | some part => part :: reversed)

def percentQuery (heap : Heap) (template : Array UInt8) (rhs : Value) : Except Error Value := do
  let args ← percentArguments heap rhs
  let pieces ← scanPercent heap rhs template.toList args .literal []
  packFragments pieces

def percentAt (template : Array UInt8) (rhs : Value) : Meaning Value :=
  fun state => fromExcept (percentQuery state.heap template rhs) state

end Silmaril.Languages.Starlark.Lists
