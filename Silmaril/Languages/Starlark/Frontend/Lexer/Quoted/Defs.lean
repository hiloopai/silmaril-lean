module

public import Init

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend.Quoted

inductive RadixEscape where
  | hex | shortUnicode | longUnicode
  deriving DecidableEq, Repr

def RadixEscape.width : RadixEscape → Nat
  | .hex => 2
  | .shortUnicode => 4
  | .longUnicode => 8

inductive EscapeError where
  | truncated
  | unknown (c : Char)
  | shortDigits (form : RadixEscape)
  | invalidDigits (form : RadixEscape)
  | nonAsciiOctal (value : Nat)
  | nonAsciiHex (value : Nat)
  | octalByteRange (value : Nat)
  | unicodeRange (value : Nat)
  | surrogate (value : Nat)
  | exhausted
  deriving DecidableEq, Repr

inductive EscapeTag where
  | continuation | simple (c : Char) | octal (digit : Nat) | fixed (form : RadixEscape) | unknown
  deriving DecidableEq

def tag (c : Char) : EscapeTag :=
  match c with
  | '\n' => .continuation
  | 'a' => .simple '\x07'
  | 'b' => .simple '\x08'
  | 'f' => .simple '\x0c'
  | 'n' => .simple '\n'
  | 'r' => .simple '\r'
  | 't' => .simple '\t'
  | 'v' => .simple '\x0b'
  | '\\' | '\'' | '"' => .simple c
  | 'x' => .fixed .hex
  | 'u' => .fixed .shortUnicode
  | 'U' => .fixed .longUnicode
  | _ => if '0' ≤ c && c ≤ '7' then .octal (c.toNat - '0'.toNat) else .unknown

def isOctal (c : Char) : Bool := '0' ≤ c && c ≤ '7'

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def hexValue (digits : List Char) : Option Nat :=
  digits.foldlM (fun seed c => (hexDigit c).map (fun d => 16 * seed + d)) 0

def octalValue (seed : Nat) (digits : List Char) : Nat :=
  digits.foldl (fun n c => 8 * n + (c.toNat - '0'.toNat)) seed

def takeOctal : Nat → List Char → List Char
  | cap + 1, c :: rest => if isOctal c then c :: takeOctal cap rest else []
  | _, _ => []

def octalScalar (octal : Nat) : Except EscapeError Char :=
  if octal > 127 then .error (.nonAsciiOctal octal) else .ok (Char.ofNat octal)

def fixedScalar (form : RadixEscape) (value : Nat) : Except EscapeError Char :=
  if form = .hex then
    if value > 127 then .error (.nonAsciiHex value) else .ok (Char.ofNat value)
  else if 0x10ffff < value then .error (.unicodeRange value)
  else if 0xd800 ≤ value ∧ value < 0xe000 then .error (.surrogate value)
  else .ok (Char.ofNat value)

/-- Go decides truncation by byte count, before validating any digits.
Inspect at most `width` scalars: each costs at least one byte. -/
def short (width : Nat) (input : List Char) : Bool :=
  ((input.take width).map Char.utf8Size).sum < width

/-- An escape consumes its sigil and exactly the selected digit prefix.
The untouched suffix is part of the result, not reparsed inside this step. -/
def escape : List Char → Except EscapeError (Option Char × List Char)
  | [] => .error .truncated
  | c :: rest =>
    match tag c with
    | .continuation => .ok (none, rest)
    | .simple decoded => .ok (some decoded, rest)
    | .unknown => .error (.unknown c)
    | .octal seed => do
      let digits := takeOctal 2 rest
      let decoded ← octalScalar (octalValue seed digits)
      return (some decoded, rest.drop digits.length)
    | .fixed form => do
      if short form.width rest then throw (.shortDigits form)
      let some value := hexValue (rest.take form.width) | throw (.invalidDigits form)
      let decoded ← fixedScalar form value
      return (some decoded, rest.drop form.width)

/-- `body` has already been delimited and had physical CR/CRLF normalized.
Raw mode preserves every body scalar, including backslashes and NULs. -/
def decode (raw : Bool) (body : List Char) : Except EscapeError String :=
  if raw then .ok (String.ofList body)
  else (go (body.length + 1) body []).map String.ofList
where
  go : Nat → List Char → List Char → Except EscapeError (List Char)
    | _, [], acc => .ok acc.reverse
    | 0, _ :: _, _ => .error .exhausted
    | fuel + 1, c :: tail, acc =>
      if c = '\\' then do
        let (decoded, rest) ← escape tail
        go fuel rest (decoded.elim acc (· :: acc))
      else go fuel tail (c :: acc)

end Silmaril.Languages.Starlark.Frontend.Quoted
