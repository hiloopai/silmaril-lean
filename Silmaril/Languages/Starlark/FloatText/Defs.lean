module

public import Silmaril.Languages.Starlark.IntegerText.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.FloatText

open IntegerText (digitCode scanDigits splitSign)

inductive Radix where
  | decimal | hexadecimal
  deriving DecidableEq, Repr

def Radix.digitBase : Radix → Nat
  | .decimal => 10
  | .hexadecimal => 16

def Radix.powerBase : Radix → Nat
  | .decimal => 10
  | .hexadecimal => 2

def Radix.fractionScale : Radix → Nat
  | .decimal => 1
  | .hexadecimal => 4

def Radix.exponentMark : Radix → Char → Bool
  | .decimal, c => c == 'e' || c == 'E'
  | .hexadecimal, c => c == 'p' || c == 'P'

/-- An exact coefficient times a power of ten or two. The sign is kept
separate even at coefficient zero. This is not a source numeral token. -/
structure Finite where
  negative : Bool
  radix : Radix
  coefficient : Nat
  exponent : Int
  deriving DecidableEq, Repr

inductive Token where
  | finite (value : Finite)
  | infinity (negative : Bool)
  | nan
  deriving DecidableEq, Repr

def asciiLower (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def special (negative : Bool) (chars : List Char) : Option Token :=
  match chars.map asciiLower with
  | ['i', 'n', 'f'] | ['i', 'n', 'f', 'i', 'n', 'i', 't', 'y'] => some (.infinity negative)
  | ['n', 'a', 'n'] => some .nan
  | _ => none

/-- A separator joins two digits. The hexadecimal prefix may serve as the
first digit for this rule, but does not contribute a digit to the result. -/
def cleanDigits (base : Nat) : Bool → List Char → Option (List Char)
  | _, [] => some []
  | previous, c :: rest =>
    if c = '_' then
      match rest with
      | [] => none
      | d :: tail =>
        if previous && d != '_' && digitCode d < base then
          (cleanDigits base true tail).map (d :: ·)
        else none
    else if digitCode c < base then (cleanDigits base true rest).map (c :: ·) else none

def radixParts : List Char → Radix × List Char
  | '0' :: 'x' :: rest | '0' :: 'X' :: rest => (.hexadecimal, rest)
  | rest => (.decimal, rest)

def beforeMark (mark : Char → Bool) (chars : List Char) : List Char × Option (List Char) :=
  let (head, suffix) := chars.span (!mark ·)
  (head, match suffix with | [] => none | _ :: rest => some rest)

def mantissaParts (chars : List Char) : List Char × List Char :=
  let (whole, fraction) := beforeMark (· == '.') chars
  (whole, fraction.getD [])

def mantissa (radix : Radix) (chars : List Char) : Option (Nat × Nat) := do
  let (whole, fraction) := mantissaParts chars
  let whole ← cleanDigits radix.digitBase (decide (radix = .hexadecimal)) whole
  let fraction ← cleanDigits radix.digitBase false fraction
  let digits := whole ++ fraction
  if digits.isEmpty then none else
    let coefficient ← scanDigits radix.digitBase digits 0
    some (coefficient, fraction.length)

def readExponent (radix : Radix) : Option (List Char) → Option Int
  | none => if radix = .decimal then some 0 else none
  | some chars => do
    let (negative, body) := splitSign chars
    let digits ← cleanDigits 10 false body
    if digits.isEmpty then none else
      let n ← scanDigits 10 digits 0
      some (IntegerText.signed negative n)

def fromParts (negative : Bool) (radix : Radix) (coefficient places : Nat) (exponent : Int) : Finite :=
  ⟨negative, radix, coefficient, exponent - (places * radix.fractionScale : Nat)⟩

def numeral (negative : Bool) (radix : Radix) (chars : List Char) : Option Finite := do
  let (significand, power) := beforeMark radix.exponentMark chars
  let (coefficient, places) ← mantissa radix significand
  let exponent ← readExponent radix power
  some (fromParts negative radix coefficient places exponent)

/-- Recognize the entire signed string, without computing powers or rounding. -/
def parse (chars : List Char) : Option Token :=
  let (negative, body) := splitSign chars
  match special negative body with
  | some token => some token
  | none =>
    let (radix, rest) := radixParts body
    (numeral negative radix rest).map Token.finite

end Silmaril.Languages.Starlark.FloatText
