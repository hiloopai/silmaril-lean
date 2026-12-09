module

public import Silmaril.Languages.Rust.Syntax.ExternBlock

/-! # Scoped ABI spelling decoding for Rust extern blocks -/

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Printable ASCII code points in the extern ABI spelling fragment. -/
def ExternAbiPrintable (n : Nat) : Prop := 32 ≤ n ∧ n ≤ 126

instance (n : Nat) : Decidable (ExternAbiPrintable n) :=
  inferInstanceAs (Decidable (32 ≤ n ∧ n ≤ 126))

/-- The numeric value of a hexadecimal digit. Callers check the digit class. -/
def externAbiHexValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- Two hexadecimal digits specifying one printable ASCII character. -/
def ExternAbiHexChar (hi lo out : Char) : Prop :=
  let value := externAbiHexValue hi * 16 + externAbiHexValue lo
  hi.isHexDigit ∧ lo.isHexDigit ∧ ExternAbiPrintable value ∧ Char.ofNat value = out

private def decodeHexChar (hi lo : Char) : Option Char :=
  let value := externAbiHexValue hi * 16 + externAbiHexValue lo
  if hi.isHexDigit && lo.isHexDigit && decide (ExternAbiPrintable value) then
    some (Char.ofNat value)
  else none

private def abiUnicodeChar (c : Char) : Bool := c.isHexDigit || c == '_'

/-- A printable Unicode escape has one to six digits, with underscores only
following the first digit. Only printable ASCII results enter the ABI profile. -/
def ExternAbiUnicodeChar (digits : List Char) (out : Char) : Prop :=
  let value := (digits.filter Char.isHexDigit).foldl (fun n c => n * 16 + externAbiHexValue c) 0
  digits.head?.any Char.isHexDigit ∧ digits.all abiUnicodeChar ∧
    (digits.filter Char.isHexDigit).length ≤ 6 ∧ ExternAbiPrintable value ∧ Char.ofNat value = out

private def decodeUnicodeChar (digits : List Char) : Option Char :=
  let hex := digits.filter Char.isHexDigit
  let value := hex.foldl (fun n c => n * 16 + externAbiHexValue c) 0
  if digits.head?.any Char.isHexDigit && digits.all abiUnicodeChar &&
      decide (hex.length ≤ 6) && decide (ExternAbiPrintable value) then some (Char.ofNat value)
  else none

/-- Rust's ASCII whitespace skipped after a string continuation. -/
def externAbiContinuationSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The ordinary payload, including its closing quote. Hexadecimal/Unicode
escapes emit one printable character; line continuations emit nothing. -/
inductive ExternAbiOrdinaryPayload : List Char → List Char → Prop where
  | close : ExternAbiOrdinaryPayload ['"'] []
  | plain {c : Char} {written decoded : List Char}
      (printable : ExternAbiPrintable c.toNat) (notQuote : c ≠ '"') (notEscape : c ≠ '\\')
      (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload (c :: written) (c :: decoded)
  | hex {hi lo out : Char} {written decoded : List Char}
      (digit : ExternAbiHexChar hi lo out) (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload ('\\' :: 'x' :: hi :: lo :: written) (out :: decoded)
  | unicode {hi lo out : Char} {written decoded : List Char}
      (digit : ExternAbiHexChar hi lo out) (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload ('\\' :: 'u' :: '{' :: hi :: lo :: '}' :: written) (out :: decoded)

  | unicodeDigits {digits written decoded : List Char} {out : Char}
      (digit : ExternAbiUnicodeChar digits out) (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload ('\\' :: 'u' :: '{' :: (digits ++ '}' :: written)) (out :: decoded)
  | continuation {skipped written decoded : List Char}
      (spaces : skipped.all externAbiContinuationSpace)
      (stop : written.head?.any externAbiContinuationSpace = false)
      (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload ('\\' :: '\n' :: (skipped ++ written)) decoded
  | continuationCrLf {skipped written decoded : List Char}
      (spaces : skipped.all externAbiContinuationSpace)
      (stop : written.head?.any externAbiContinuationSpace = false)
      (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload ('\\' :: '\r' :: '\n' :: (skipped ++ written)) decoded

private def decodeOrdinaryPayload : List Char → Option (List Char)
  | ['"'] => some []
  | '\\' :: 'x' :: hi :: lo :: rest => do
    let c ← decodeHexChar hi lo
    return c :: (← decodeOrdinaryPayload rest)
  | '\\' :: 'u' :: '{' :: input => do
    match h : input.dropWhile abiUnicodeChar with
    | '}' :: rest =>
      have _shorter : ('}' :: rest).length ≤ input.length :=
        h ▸ (List.dropWhile_suffix (l := input) abiUnicodeChar).length_le
      let c ← decodeUnicodeChar (input.takeWhile abiUnicodeChar)
      return c :: (← decodeOrdinaryPayload rest)
    | _ => none
  | '\\' :: '\n' :: rest =>
    have := (List.dropWhile_suffix (l := rest) externAbiContinuationSpace).length_le
    decodeOrdinaryPayload (rest.dropWhile externAbiContinuationSpace)
  | '\\' :: '\r' :: '\n' :: rest =>
    have := (List.dropWhile_suffix (l := rest) externAbiContinuationSpace).length_le
    decodeOrdinaryPayload (rest.dropWhile externAbiContinuationSpace)
  | c :: rest =>
    if ExternAbiPrintable c.toNat ∧ c ≠ '"' ∧ c ≠ '\\' then
      (decodeOrdinaryPayload rest).map (c :: ·)
    else none
  | [] => none
termination_by written => written.length
decreasing_by
  all_goals simp_wf
  all_goals (try simp_all only [List.length_cons]); all_goals omega

/-- A raw payload preserves each printable character verbatim, except the
closing quote, which must be followed by exactly the opening hash count. -/
inductive ExternAbiRawPayload (hashes : Nat) : List Char → List Char → Prop where
  | close : ExternAbiRawPayload hashes ('"' :: List.replicate hashes '#') []
  | plain {c : Char} {written decoded : List Char}
      (printable : ExternAbiPrintable c.toNat) (notQuote : c ≠ '"')
      (tail : ExternAbiRawPayload hashes written decoded) :
      ExternAbiRawPayload hashes (c :: written) (c :: decoded)

private def decodeRawPayload (hashes : Nat) : List Char → Option (List Char)
  | '"' :: rest => if rest = List.replicate hashes '#' then some [] else none
  | c :: rest =>
    if ExternAbiPrintable c.toNat then (decodeRawPayload hashes rest).map (c :: ·) else none
  | [] => none

/-- The raw opening delimiter after `r`, counted from zero. -/
inductive ExternAbiRawOpening : Nat → List Char → List Char → Prop where
  | hash {hashes : Nat} {written decoded : List Char}
      (rest : ExternAbiRawOpening (hashes + 1) written decoded) :
      ExternAbiRawOpening hashes ('#' :: written) decoded
  | quote {hashes : Nat} {written decoded : List Char} (bounded : hashes ≤ 255)
      (body : ExternAbiRawPayload hashes written decoded) :
      ExternAbiRawOpening hashes ('"' :: written) decoded

private def decodeRawOpening (hashes : Nat) : List Char → Option (List Char)
  | '#' :: rest => decodeRawOpening (hashes + 1) rest
  | '"' :: rest => if hashes ≤ 255 then decodeRawPayload hashes rest else none
  | _ => none

/-- Exact correspondence between a whole ABI spelling and the decoded
string in the bounded fragment. Delimiters and escapes live in the written
spelling. The decoded value does not replace the AST's literal token. -/
inductive ExternAbiDecoded : List Char → String → Prop where
  | ordinary {written decoded : List Char} (body : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiDecoded ('"' :: written) (String.ofList decoded)
  | raw {written decoded : List Char} (opening : ExternAbiRawOpening 0 written decoded) :
      ExternAbiDecoded ('r' :: written) (String.ofList decoded)

private def decodeAbiChars : List Char → Option String
  | '"' :: rest => (decodeOrdinaryPayload rest).map String.ofList
  | 'r' :: rest => (decodeRawOpening 0 rest).map String.ofList
  | _ => none

/-- Decode ordinary printable ASCII, printable `\xNN` and `\u{...}` escapes,
and LF/CRLF continuations, or a printable ASCII raw payload without interior
quotes. The whole spelling must match. -/
def decodeExternAbiSpelling (spelling : String) : Option String :=
  decodeAbiChars spelling.toList

private def variadicAbiNames : List String := ["C", "C-unwind", "cdecl", "cdecl-unwind"]

/-- Eligibility in this extern declaration profile. The omission denotes the
C default. An explicit token must decode to one of the four listed names. -/
def ExternAbiVariadic : Option ExternAbi → Prop
  | none => True
  | some abi => ∃ name, ExternAbiDecoded abi.spelling.toList name ∧ name ∈ variadicAbiNames

/-- Test the ABI spelling policy for variadic declarations. ABI decoding or
eligibility does not affect a nonvariadic member. -/
def supportsForeignVariadicAbi : Option ExternAbi → Bool
  | none => true
  | some abi => (decodeExternAbiSpelling abi.spelling).any (variadicAbiNames.contains ·)

end Silmaril.Languages.Rust.Grammar
