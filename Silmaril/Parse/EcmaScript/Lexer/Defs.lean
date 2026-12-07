module

public import Silmaril.Parse.ByteParse.Defs
public import Silmaril.Parse.EcmaScript.Syntax.Defs

/-!
# Tokens for the ECMAScript syntax slice

The lexical grammar of ECMA-262, 17th edition (ECMAScript 2026, §12,
<https://262.ecma-international.org/17.0/#sec-ecmascript-language-lexical-grammar>),
restricted to the token kinds used by `Silmaril.Parse.EcmaScript.Defs`. The
input is a decoded Unicode string; every token records the byte offset where it
starts and whether a line terminator precedes it, which is what automatic
semicolon insertion (§12.10) and the `[no LineTerminator here]` restrictions
need.

Accepted exactly as ECMA-262 specifies:

* `WhiteSpace` (TAB, VT, FF, ZWNBSP and every `Space_Separator` code point of
  Unicode 17: U+0020, U+00A0, U+1680, U+2000–U+200A, U+202F, U+205F, U+3000)
  and `LineTerminator` (LF, CR, LS, PS);
* `SingleLineComment`, `MultiLineComment` (a comment containing a line
  terminator counts as one), and a `HashbangComment` at the very start;
* all `Punctuator`s (`?.` and `...` are tokens that the parser then rejects);
* `NumericLiteral` in its decimal, `0x`, `0o` and `0b` forms with an optional
  `BigInt` suffix `n`, and the rule that the source character immediately
  after a literal is not an `IdentifierStart` or a decimal digit;
* `StringLiteral` with every strict-mode escape: single-character escapes,
  `\0` not followed by a digit, `\xHH`, `\uHHHH`, `\u{…}`, line
  continuations and `NonEscapeCharacter`s.

Rejected (the slice is a subset of the language):

* identifiers outside ASCII `[A-Za-z$_][A-Za-z0-9$_]*`, and `\u` escapes in
  identifiers;
* numeric separators `_`, legacy octal `01` and `NonOctalDecimalIntegerLiteral`
  `08` (both strict-mode errors);
* legacy octal escapes `\1`–`\7`, `\8`, `\9` (strict-mode errors), and string
  values that are not well-formed Unicode (an unpaired surrogate escape);
* `RegularExpressionLiteral`, template literals, private names `#x` and `@`.
  Without regular expressions, `/` and `/=` are always division punctuators;
* in the `Script` goal, the Annex B HTML-like comment openers `<!--` and
  `-->`. Rejecting them keeps every accepted script's tokens equal to its
  tokens under Annex B B.1.1.
-/

@[expose] public section

namespace Silmaril.Parse.EcmaScript

open Silmaril.Parse.ByteParse (Error Kind)

/-- Token kinds. `name` covers `IdentifierName`, so reserved words, `true`,
`false` and `null` are names; the parser decides where each is allowed. -/
inductive Tok where
  | name (name : String)
  | punct (punct : String)
  | number (text : String)
  | string (value : String)
  deriving Repr, DecidableEq, Inhabited

/-- A token, its byte offset, and whether a line terminator precedes it. -/
structure Token where
  tok : Tok
  newlineBefore : Bool
  pos : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Lexer

def isLineTerminator (c : Char) : Bool :=
  c.toNat == 0x0A || c.toNat == 0x0D || c.toNat == 0x2028 || c.toNat == 0x2029

/-- `WhiteSpace` (§12.2): TAB, VT, FF, ZWNBSP and the `Zs` code points. -/
def isWhiteSpace (c : Char) : Bool :=
  let n := c.toNat
  n == 0x09 || n == 0x0B || n == 0x0C || n == 0xFEFF || n == 0x20 || n == 0xA0 ||
    n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x202F || n == 0x205F || n == 0x3000

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isAsciiLetter (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- The ASCII part of `IdentifierStartChar`. -/
def isIdStart (c : Char) : Bool := isAsciiLetter c || c == '$' || c == '_'

/-- The ASCII part of `IdentifierPartChar`. -/
def isIdPart (c : Char) : Bool := isIdStart c || isDigit c

def hexVal? (c : Char) : Option Nat :=
  if isDigit c then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def isHex (c : Char) : Bool := (hexVal? c).isSome

/-- `Punctuator`, `DivPunctuator`, `RightBracePunctuator` and
`OptionalChainingPunctuator` (§12.8), longest first. -/
def punctuators : List String :=
  [">>>=", "...", "===", "!==", "**=", "<<=", ">>=", ">>>", "&&=", "||=", "??=",
   "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "?.", "++", "--", "+=", "-=", "*=",
   "/=", "%=", "&=", "|=", "^=", "<<", ">>", "**",
   "{", "}", "(", ")", "[", "]", ";", ",", "<", ">", "+", "-", "*", "/", "%", "&", "|",
   "^", "!", "~", "?", ":", "=", "."]

/-- The longest punctuator at the start of the input. `?.` followed by a
digit is `?` (`OptionalChainingPunctuator` has that lookahead). -/
def punct? (cs : List Char) : Option String :=
  match cs with
  | '?' :: '.' :: d :: _ => if isDigit d then some "?" else some "?."
  | _ => punctuators.find? (fun p => p.toList.isPrefixOf cs)

/-- Skip the rest of a single-line comment, stopping before the terminator. -/
def lineComment : List Char → Nat → List Char × Nat
  | [], n => ([], n)
  | c :: cs, n => if isLineTerminator c then (c :: cs, n) else lineComment cs (n + c.utf8Size)

/-- Skip a multi-line comment body up to and including `*/`; reports whether
it contained a line terminator. -/
def blockComment : List Char → Nat → Bool → Option (List Char × Nat × Bool)
  | [], _, _ => none
  | '*' :: '/' :: cs, n, nl => some (cs, n + 2, nl)
  | c :: cs, n, nl => blockComment cs (n + c.utf8Size) (nl || isLineTerminator c)

/-- Skip white space, line terminators and comments. Returns whether a line
terminator was seen, the rest and the new byte offset. -/
def skipTrivia : Nat → Bool → List Char → Nat → Except Error (Bool × List Char × Nat)
  | 0, _, _, pos => .error ⟨pos, .depth⟩
  | fuel + 1, nl, cs, pos =>
    match cs with
    | '/' :: '/' :: rest =>
      let (rest, pos') := lineComment rest (pos + 2)
      skipTrivia fuel nl rest pos'
    | '/' :: '*' :: rest =>
      match blockComment rest (pos + 2) false with
      | some (rest, pos', sawNl) => skipTrivia fuel (nl || sawNl) rest pos'
      | none => .error ⟨pos, .other "ECMAScript: unterminated comment"⟩
    | c :: rest =>
      if isWhiteSpace c then skipTrivia fuel nl rest (pos + c.utf8Size)
      else if isLineTerminator c then skipTrivia fuel true rest (pos + c.utf8Size)
      else .ok (nl, cs, pos)
    | [] => .ok (nl, [], pos)

/-- The digits of a `NumericLiteral` after its first character(s). -/
def spanWhile (p : Char → Bool) (cs : List Char) : List Char × List Char :=
  (cs.takeWhile p, cs.dropWhile p)

/-- An optional `ExponentPart`. -/
def exponent? (cs : List Char) : Option (List Char × List Char) :=
  match cs with
  | e :: rest =>
    if e == 'e' || e == 'E' then
      let (sign, rest) := match rest with
        | s :: r => if s == '+' || s == '-' then ([s], r) else ([], rest)
        | [] => ([], rest)
      let (ds, rest) := spanWhile isDigit rest
      if ds.isEmpty then none else some (e :: sign ++ ds, rest)
    else some ([], cs)
  | [] => some ([], [])

/-- A `NumericLiteral` (no separators, no legacy octal), as source text. -/
def number? (cs : List Char) : Option (List Char × List Char) := do
  let (text, rest) ← match cs with
    | '0' :: x :: rest =>
      let radix? : Option (Char → Bool) :=
        if x == 'x' || x == 'X' then some isHex
        else if x == 'o' || x == 'O' then some (fun c => '0' ≤ c && c ≤ '7')
        else if x == 'b' || x == 'B' then some (fun c => c == '0' || c == '1')
        else none
      match radix? with
      | some p =>
        let (ds, rest) := spanWhile p rest
        if ds.isEmpty then none
        else match rest with
          | 'n' :: rest => some ('0' :: x :: ds ++ ['n'], rest)
          | _ => some ('0' :: x :: ds, rest)
      | none => if isDigit x then none else decimal cs
    | _ => decimal cs
  match rest with
  | c :: _ => if isIdStart c || isDigit c || c == '\\' then none else some (text, rest)
  | [] => some (text, rest)
where
  /-- `DecimalLiteral` or `DecimalBigIntegerLiteral`. -/
  decimal (cs : List Char) : Option (List Char × List Char) :=
    match cs with
    | '.' :: rest =>
      let (frac, rest) := spanWhile isDigit rest
      if frac.isEmpty then none else do
        let (e, rest) ← exponent? rest
        some ('.' :: frac ++ e, rest)
    | _ =>
      let (int, rest) := match cs with
        | '0' :: rest => (['0'], rest)
        | _ => spanWhile isDigit cs
      if int.isEmpty then none
      else match rest with
        | 'n' :: rest => some (int ++ ['n'], rest)
        | '.' :: rest =>
          let (frac, rest) := spanWhile isDigit rest
          do let (e, rest) ← exponent? rest; some (int ++ '.' :: frac ++ e, rest)
        | _ => do let (e, rest) ← exponent? rest; some (int ++ e, rest)

/-- Exactly `n` hexadecimal digits. -/
def hexN : Nat → List Char → Nat → Option (Nat × List Char)
  | 0, cs, acc => some (acc, cs)
  | n + 1, c :: cs, acc => do let v ← hexVal? c; hexN n cs (acc * 16 + v)
  | _ + 1, [], _ => none

/-- Exactly `n` hexadecimal digits, also returning the characters used. -/
def hexNUsed (n : Nat) (cs : List Char) : Option (Nat × List Char × Nat) := do
  let (v, rest) ← hexN n cs 0
  some (v, rest, n)

/-- Hexadecimal digits up to `}` (the `CodePoint` of `\u{…}`), at most
`0x10FFFF`. -/
def hexBraced : List Char → Nat → Nat → Option (Nat × List Char × Nat)
  | '}' :: cs, acc, used => if used > 0 then some (acc, cs, used + 1) else none
  | c :: cs, acc, used => do
    let v ← hexVal? c
    let acc := acc * 16 + v
    if acc ≤ 0x10FFFF then hexBraced cs acc (used + 1) else none
  | [], _, _ => none

/-- After `\u`: one UTF-16 code unit or code point, the rest, and the number
of (ASCII) characters used. -/
def unicodeEscape? (cs : List Char) : Option (Nat × List Char × Nat) :=
  match cs with
  | '{' :: rest => do let (v, rest, used) ← hexBraced rest 0 0; some (v, rest, used + 1)
  | _ => hexNUsed 4 cs

/-- Decode an escape after the backslash. `none`: the escape is rejected.
`some (none, rest, n)`: a `LineContinuation` (no code point). `n` is the number
of bytes used after the backslash. -/
def escape? (cs : List Char) : Option (Option Char × List Char × Nat) :=
  match cs with
  | [] => none
  | c :: rest =>
    if isLineTerminator c then
      match c, rest with
      | '\r', '\n' :: rest => some (none, rest, 2)
      | _, _ => some (none, rest, c.utf8Size)
    else match c with
      | 'n' => some (some '\n', rest, 1)
      | 't' => some (some '\t', rest, 1)
      | 'r' => some (some '\r', rest, 1)
      | 'b' => some (some (Char.ofNat 0x08), rest, 1)
      | 'f' => some (some (Char.ofNat 0x0C), rest, 1)
      | 'v' => some (some (Char.ofNat 0x0B), rest, 1)
      | '0' => match rest with
        | d :: _ => if isDigit d then none else some (some (Char.ofNat 0), rest, 1)
        | [] => some (some (Char.ofNat 0), rest, 1)
      | 'x' => do let (v, rest) ← hexN 2 rest 0; some (some (Char.ofNat v), rest, 3)
      | 'u' => do
        let (v, rest, used) ← unicodeEscape? rest
        if 0xD800 ≤ v && v < 0xDC00 then
          -- A high surrogate must be followed by an escaped low surrogate.
          match rest with
          | '\\' :: 'u' :: rest => do
            let (w, rest, used') ← unicodeEscape? rest
            if 0xDC00 ≤ w && w < 0xE000 then
              some (some (Char.ofNat (0x10000 + (v - 0xD800) * 0x400 + (w - 0xDC00))), rest,
                used + used' + 3)
            else none
          | _ => none
        else if 0xDC00 ≤ v && v < 0xE000 then none
        else some (some (Char.ofNat v), rest, used + 1)
      | _ => if isDigit c then none else some (some c, rest, c.utf8Size)

/-- The body of a string literal after its opening quote: the string value,
the rest after the closing quote, and the byte offset after it. -/
def stringBody (quote : Char) : Nat → List Char → Nat → List Char →
    Except Error (String × List Char × Nat)
  | 0, _, pos, _ => .error ⟨pos, .depth⟩
  | fuel + 1, cs, pos, acc =>
    match cs with
    | [] => .error ⟨pos, .other "ECMAScript: unterminated string literal"⟩
    | c :: rest =>
      if c == quote then .ok (String.ofList acc.reverse, rest, pos + 1)
      else if c == '\\' then
        match escape? rest with
        | some (out, rest', used) =>
          stringBody quote fuel rest' (pos + 1 + used)
            (match out with | some o => o :: acc | none => acc)
        | none => .error ⟨pos, .other "ECMAScript: unsupported string escape"⟩
      else if c.toNat == 0x0A || c.toNat == 0x0D then
        .error ⟨pos, .other "ECMAScript: line terminator in string literal"⟩
      else stringBody quote fuel rest (pos + c.utf8Size) (c :: acc)

/-- Tokenize a whole source text for a goal. Positions start at `base`. -/
def tokenize (goal : Goal) (base : Nat) (input : List Char) : Except Error (Array Token) :=
  -- A `HashbangComment` may only appear at the very start (§12.5).
  let (input, start) := match input with
    | '#' :: '!' :: rest => lineComment rest (base + 2)
    | _ => (input, base)
  loop (input.length + 1) input start #[]
where
  loop : Nat → List Char → Nat → Array Token → Except Error (Array Token)
  | 0, _, pos, _ => .error ⟨pos, .depth⟩
  | fuel + 1, cs, pos, acc => do
    let (nl, cs, pos) ← skipTrivia (fuel + 1) false cs pos
    match cs with
    | [] => .ok acc
    | c :: rest =>
      if goal == .script && ("<!--".toList.isPrefixOf cs || "-->".toList.isPrefixOf cs) then
        .error ⟨pos, .other "ECMAScript: HTML-like comment in Script"⟩
      else if isIdStart c then
        let (ident, rest) := spanWhile isIdPart cs
        match rest with
        | '\\' :: _ => .error ⟨pos, .other "ECMAScript: escaped identifier"⟩
        | _ =>
          loop fuel rest (pos + ident.length)
            (acc.push ⟨.name (String.ofList ident), nl, pos⟩)
      else if isDigit c || (c == '.' && (rest.head?.map isDigit).getD false) then
        match number? cs with
        | some (text, rest) =>
          loop fuel rest (pos + text.length) (acc.push ⟨.number (String.ofList text), nl, pos⟩)
        | none => .error ⟨pos, .other "ECMAScript: malformed or unsupported numeric literal"⟩
      else if c == '"' || c == '\'' then do
        let (value, rest, pos') ← stringBody c (fuel + 1) rest (pos + 1) []
        loop fuel rest pos' (acc.push ⟨.string value, nl, pos⟩)
      else match punct? cs with
        | some p =>
          loop fuel (cs.drop p.length) (pos + p.length) (acc.push ⟨.punct p, nl, pos⟩)
        | none => .error ⟨pos, .other "ECMAScript: unsupported character"⟩

end Lexer

end Silmaril.Parse.EcmaScript
