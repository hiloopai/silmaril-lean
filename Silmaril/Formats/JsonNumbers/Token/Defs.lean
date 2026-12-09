module

public import Silmaril.Formats.JsonNumbers.Defs
public import Silmaril.Formats.JsonWire.Ast.Defs

/-!
# RFC 8259 number token CST

`Token` represents a whole numeric lexeme (§6), including the spelling of every component.
`parse?` consumes the entire byte list. Whitespace and structural delimiters belong to the
surrounding JSON text. Integer and digit fields carry checks for the corresponding `JsonBytes`
rules, and `Token.render` reconstructs the input bytes from the fields.

`Token.toDecimal` lowers to the `JsonWire` decimal AST with a coefficient and a base-ten
exponent. `Token.denote` gives its exact rational value and identifies the spellings of zero.
Parsing, rendering and lowering to `Decimal` work without expanding powers of ten. Computing
the rational may expand a power of ten, so clients with resource bounds can inspect the CST
or `Decimal` before evaluating it.

See RFC 8259 §6 (bibliography entry `rfc8259`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonNumbers

/-- The case of the exponent marker. -/
inductive ExponentMarker where
  | lower | upper
  deriving DecidableEq, Repr

/-- The optional sign following the exponent marker. -/
inductive ExponentSign where
  | implicit | plus | minus
  deriving DecidableEq, Repr

def ExponentMarker.byte : ExponentMarker → UInt8
  | .lower => 0x65
  | .upper => 0x45

def ExponentSign.render : ExponentSign → List UInt8
  | .implicit => []
  | .plus => [0x2B]
  | .minus => [0x2D]

namespace Token

/-- The executable check for `JsonBytes.digits`. -/
def digitsB (bs : List UInt8) : Bool := !bs.isEmpty && bs.all isDigit

/-- The executable check for `JsonBytes.int`. -/
def integerB : List UInt8 → Bool
  | 0x30 :: bs => bs.isEmpty
  | bs => digitsB bs

end Token

/-- A nonempty ASCII digit sequence, retaining all leading and trailing zeroes. -/
abbrev Digits := { bs : List UInt8 // Token.digitsB bs = true }

/-- The spelling of an exponent, including its marker, optional sign and digits. -/
structure Exponent where
  marker : ExponentMarker
  sign : ExponentSign
  digits : Digits
  deriving DecidableEq, Repr

def Exponent.render (e : Exponent) : List UInt8 :=
  e.marker.byte :: (e.sign.render ++ e.digits.val)

/-- A checked concrete syntax tree for one RFC numeric lexeme. -/
structure Token where
  negative : Bool
  integer : { bs : List UInt8 // Token.integerB bs = true }
  fraction : Option Digits
  exponent : Option Exponent
  deriving DecidableEq, Repr

namespace Token

def renderFraction : Option Digits → List UInt8
  | none => []
  | some f => 0x2E :: f.val

def renderExponent : Option Exponent → List UInt8
  | none => []
  | some e => e.render

def renderUnsigned (t : Token) : List UInt8 :=
  t.integer.val ++ (renderFraction t.fraction ++ renderExponent t.exponent)

/-- Recover the exact token bytes. -/
def render (t : Token) : List UInt8 :=
  if t.negative then 0x2D :: t.renderUnsigned else t.renderUnsigned

/-- Lower the token to the exact decimal representation used by the JSON wire AST. -/
def toDecimal (t : Token) : JsonWire.Decimal :=
  let fraction := (t.fraction.map Subtype.val).getD []
  let exponent := (t.exponent.map fun e => expValue (e.sign.render ++ e.digits.val)).getD 0
  ⟨t.negative, digitsValue (t.integer.val ++ fraction), exponent - fraction.length⟩

/-- The normalized exact rational value. -/
def denote (t : Token) : ℚ :=
  let d := t.toDecimal
  let magnitude := (d.coefficient : ℚ) * (10 : ℚ) ^ d.exponent
  if d.negative then -magnitude else magnitude

namespace Internal

def checked (p : List UInt8 → Bool) (bs : List UInt8) :
    Option { w : List UInt8 // p w = true } :=
  if h : p bs = true then some ⟨bs, h⟩ else none

def splitSign : List UInt8 → Bool × List UInt8
  | 0x2D :: bs => (true, bs)
  | bs => (false, bs)

def splitExponentSign : List UInt8 → ExponentSign × List UInt8
  | 0x2B :: bs => (.plus, bs)
  | 0x2D :: bs => (.minus, bs)
  | bs => (.implicit, bs)

def parseExponentBody? (marker : ExponentMarker) (bs : List UInt8) : Option Exponent := do
  let (sign, digits) := splitExponentSign bs
  return ⟨marker, sign, ← checked digitsB digits⟩

def parseExponent? : List UInt8 → Option (Option Exponent)
  | [] => some none
  | 0x65 :: bs => (parseExponentBody? .lower bs).map some
  | 0x45 :: bs => (parseExponentBody? .upper bs).map some
  | _ => none

def parseFraction? : List UInt8 → Option (Option Digits × List UInt8)
  | 0x2E :: bs => do
    let f ← checked digitsB (bs.takeWhile isDigit)
    return (some f, bs.dropWhile isDigit)
  | bs => some (none, bs)

end Internal

open Internal in
/-- Parse one RFC 8259 number lexeme, consuming every input byte. -/
def parse? (bs : List UInt8) : Option Token := do
  let (negative, unsigned) := splitSign bs
  let integer ← checked integerB (unsigned.takeWhile isDigit)
  let (fraction, suffix) ← parseFraction? (unsigned.dropWhile isDigit)
  let exponent ← parseExponent? suffix
  return ⟨negative, integer, fraction, exponent⟩

end Token
end Silmaril.Formats.JsonNumbers

end
