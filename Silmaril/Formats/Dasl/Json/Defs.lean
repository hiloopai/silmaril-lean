module

public import Silmaril.Formats.Dasl.Defs
public import Silmaril.Formats.JsonWire.Lexer.Defs

/-! An RFC 8259 profile with standard DASL values as its semantic objects.
   Dictionaries are unordered and admit unique scalar-Unicode keys. Arrays
   retain order. This API has no dependency on source storage or an index. -/

@[expose] public section

namespace Silmaril.Formats.Dasl.Json

/-- Prepend the base-ten digits of a word-sized magnitude. The caller
supplies fuel at least the number of digits. -/
def decimalDigits : Nat → Nat → List Char → List Char
  | 0, _, digits => digits
  | fuel + 1, n, digits =>
    let digits := Char.ofNat (48 + n % 10) :: digits
    let next := n / 10
    if next = 0 then digits else decimalDigits fuel next digits

/-- The canonical signed decimal token for a DASL integer. -/
def signedDigits (bits : UInt64) : List Char :=
  match bits.toInt64.toInt with
  | .ofNat n => decimalDigits 19 n []
  | .negSucc n => '-' :: decimalDigits 19 (n + 1) []

/-- Reconstruct a number token from a value in this profile's numeric image.
A DASL byte string in that image carries the original UTF-8 number token. -/
def numberLexeme? : Value → Option ByteArray
  | .i64 bits => some (String.ofList (signedDigits bits)).toUTF8
  | .bytes bytes => some bytes
  | _ => none

/-- Prefer a native signed integer only if it regenerates the exact token.
The fallback uses the DASL byte-string constructor, which is otherwise absent
from JSON. In particular this retains `-0`, decimal points and exponent spelling. -/
def lowerNumber (token : String) (number : JsonWire.Decimal) : Value :=
  if number.exponent != 0 then .bytes token.toUTF8 else
  let n : Int := bif number.negative then -(number.coefficient : Int) else number.coefficient
  let bits := (Int64.ofInt n).toUInt64
  if signedDigits bits = token.toList then .i64 bits else .bytes token.toUTF8

/-- Check a complete RFC 8259 number token and preserve its original spelling. -/
def numberToken? (token : String) : Option Value :=
  do
  let .finite number ← JsonWire.Internal.decimal? .rfc8259 token.toList | none
  pure (lowerNumber token number)

/-- Lex one complete token, with no surrounding JSON whitespace. -/
def token? (text : String) : Option JsonWire.Internal.Token := do
  let c :: rest := text.toList | none
  let (token, _, []) ← JsonWire.Internal.step .rfc8259 c rest | none
  token

/-- Decode a JSON string token as Unicode scalar text. An unpaired surrogate
is a checked rejection, including in dictionary keys. -/
def keyToken? (text : String) : Option String := do
  let .string units ← token? text | none
  JsonWire.unitsString? units

/-- Check and lower one complete scalar token. JSON `null` is a present DASL value. -/
def scalarToken? (text : String) : Option Value := do
  match ← token? text with
  | .null => some .null
  | .bool b => some (.bool b)
  | .string units => .string <$> JsonWire.unitsString? units
  | .number (.finite number) => some (lowerNumber text number)
  | _ => none

/-- Observing JSON-shaped DASL values uses the existing typed JSON steps.
A missing member, an out-of-bounds index or a step of the wrong kind is absent. -/
def step? : Value → JsonStep → Option Value
  | .dict keys values, .key key => if h : key ∈ keys then some (values ⟨key, h⟩) else none
  | .list len values, .index i => if h : i < len then some (values ⟨i, h⟩) else none
  | _, _ => none

/-- The empty path returns the root, even if the root is null. -/
def lookup (root : Value) : JsonPath → Option Value
  | [] => some root
  | step :: rest => (step? root step).bind (lookup · rest)

end Silmaril.Formats.Dasl.Json
