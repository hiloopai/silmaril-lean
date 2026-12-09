module

public import Init.Data.Char.Basic
public import Init.Data.List.Basic

@[expose] public section

namespace Silmaril.Languages.Starlark.IntegerText

/-- The ASCII digit alphabet shared by source numerals and `int` text input.
Letters use the same code in either case; 36 is not an admitted digit. -/
def digitCode (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'z' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'Z' then c.toNat - 'A'.toNat + 10
  else 36

/-- Exact Horner accumulation. `base` is checked separately by the builtin. -/
def scanDigits (base : Nat) : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
    let digit := digitCode c
    if digit < base then scanDigits base rest (base * acc + digit) else none

def splitSign : List Char → Bool × List Char
  | '+' :: rest => (false, rest)
  | '-' :: rest => (true, rest)
  | rest => (false, rest)

def prefixBase : Char → Nat
  | 'b' | 'B' => 2
  | 'o' | 'O' => 8
  | 'x' | 'X' => 16
  | _ => 0

def effectiveBase (base : Nat) : Nat := if base = 0 then 10 else base

def finishDigits (base : Nat) (digits : List Char) : Option Nat :=
  if digits.isEmpty then none else scanDigits base digits 0

def leadingZero : List Char → Bool
  | '0' :: _ :: _ => true
  | _ => false

def detectedBase : List Char → Nat
  | '0' :: c :: _ :: _ => prefixBase c
  | _ => 0

def takesPrefix (base : Nat) (text : List Char) : Prop :=
  detectedBase text ≠ 0 ∧ (base = 0 ∨ base = detectedBase text)
instance (base : Nat) (text : List Char) : Decidable (takesPrefix base text) :=
  inferInstanceAs (Decidable (detectedBase text ≠ 0 ∧ (base = 0 ∨ base = detectedBase text)))

def autoZeros (base : Nat) (text : List Char) : Prop :=
  base = 0 ∧ detectedBase text = 0 ∧ leadingZero text = true
instance (base : Nat) (text : List Char) : Decidable (autoZeros base text) :=
  inferInstanceAs (Decidable (base = 0 ∧ detectedBase text = 0 ∧ leadingZero text = true))

/-- A recognized prefix must have a following character. If it disagrees
with an explicit radix, retain the entire text after the sign. Without a
recognized prefix, auto-base accepts a multi-character leading zero form
only when every character is zero. -/
def magnitude (base : Nat) (text : List Char) : Option Nat :=
  if takesPrefix base text then finishDigits (detectedBase text) (text.drop 2)
  else if autoZeros base text then
    if text.all (· == '0') then some 0 else none
  else finishDigits (effectiveBase base) text

def signed (negative : Bool) (n : Nat) : Int := if negative then -(n : Int) else n

/-- No whitespace, second sign, digit separator or Unicode digit is
recognized. Callers admit only radices 0 and 2 through 36. -/
def parse (base : Nat) (text : List Char) : Option Int :=
  let (negative, digits) := splitSign text
  (magnitude base digits).map (signed negative)

end Silmaril.Languages.Starlark.IntegerText
