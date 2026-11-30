module

public import Silmaril.Languages.Rust.Token.Defs
-- The scanner is a producer of the privately constructed raw stream.
import all Silmaril.Languages.Rust.Token.Defs
import Silmaril.Languages.Rust.Token.UnicodeXid

namespace Silmaril.Languages.Rust

private def isWhitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0x200e || n == 0x200f ||
    n == 0x2028 || n == 0x2029

private def isAsciiWordStart (c : Char) : Bool := c.isAlpha || c == '_'

-- Ranges are sorted and disjoint. Neither range precedes the other exactly
-- when the singleton search key lies within the stored inclusive range.
private def inXidRanges (ranges : Array (Nat × Nat)) (n : Nat) : Bool :=
  ranges.binSearchContains (n, n) (fun left right => left.2 < right.1)

private def isWordStart (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then isAsciiWordStart c
  else inXidRanges UnicodeXid.startRanges n

private def isWordContinue (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then isAsciiWordStart c || c.isDigit
  -- The Rust Reference excludes ZWNJ and ZWJ from XID_Continue.
  else n != 0x200c && n != 0x200d && inXidRanges UnicodeXid.continueRanges n

private def prefixWidth (accept : Char → Bool) : List Char → Nat → Nat
  | c :: rest, width => if accept c then prefixWidth accept rest (width + 1) else width
  | [], width => width

private def lineWidth : List Char → Nat → Nat
  | '\r' :: '\n' :: _, width | '\n' :: _, width | [], width => width
  | _ :: rest, width => lineWidth rest (width + 1)

private def blockWidth : List Char → Nat → Nat → Option Nat
  | [], _, _ => none
  | '/' :: '*' :: rest, depth, width => blockWidth rest (depth + 1) (width + 2)
  | '*' :: '/' :: rest, depth, width =>
    if depth == 1 then some (width + 2) else blockWidth rest (depth - 1) (width + 2)
  | _ :: rest, depth, width => blockWidth rest depth (width + 1)

private def lineKind : List Char → RawKind
  | '/' :: '/' :: _ => .lineComment
  | '/' :: _ | '!' :: _ => .docComment
  | _ => .lineComment

private def blockKind : List Char → RawKind
  | '*' :: '*' :: _ | '*' :: '/' :: _ => .blockComment
  | '*' :: _ | '!' :: _ => .docComment
  | _ => .blockComment

/-- Counts in a scanner step exclude its first character. The outer scanner
uses the same source slice to construct the spelling and its byte range. -/
private abbrev ScanStep := Except (ErrorCode × Nat × String) (RawKind × Nat)

private def hasBareCr : List Char → Bool
  | '\r' :: '\n' :: rest => hasBareCr rest
  | '\r' :: _ => true
  | _ :: rest => hasBareCr rest
  | [] => false

private def commentStep (kind : RawKind) (body : List Char) (width : Nat) : ScanStep :=
  if kind = .docComment && hasBareCr (body.take (width - 1)) then
    .error (.invalidLexeme, width, "isolated carriage return in doc comment")
  else .ok (kind, width)

private def hexDigit (c : Char) : Option Nat :=
  let n := c.toNat
  if c.isDigit then some (n - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (n - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (n - 'A'.toNat + 10)
  else none

private inductive StringState where
  | body
  | escape
  | hexFirst
  | hexLast (first : Nat)
  | unicodeBrace
  | unicodeDigits (count value : Nat)

private def finishString (kind : LiteralKind) (rest : List Char) (width : Nat) : ScanStep :=
  let suffixWidth := if rest.head?.any isWordStart then prefixWidth isWordContinue rest 0 else 0
  if suffixWidth == 1 && rest.head? == some '_' then
    .error (.invalidLexeme, width + 1, "a string literal suffix cannot be a lone underscore")
  else .ok (.literal kind, width + suffixWidth)

private def stringBodyError (kind : LiteralKind) (c : Char) : Option String :=
  if (kind == .byteString || kind == .rawByteString) && c.toNat > 127 then
    some "non-ASCII character in byte string literal"
  else if (kind == .cString || kind == .rawCString) && c.toNat == 0 then
    some "NUL in C string literal"
  else none

-- Validation counts source characters and leaves escape interpretation to consumers.
private def stringStep (kind : LiteralKind) : List Char → Nat → StringState → ScanStep
  | [], width, _ => .error (.invalidLexeme, width, "unterminated string literal")
  | c :: rest, width, state =>
    let next := width + 1
    match state with
    | .body =>
      match c, rest with
      | '"', _ => finishString kind rest next
      | '\\', _ => stringStep kind rest next .escape
      | '\r', '\n' :: _ => stringStep kind rest next .body
      | '\r', _ => .error (.invalidLexeme, next, "isolated carriage return in string literal")
      | _, _ =>
        match stringBodyError kind c with
        | some message => .error (.invalidLexeme, next, message)
        | none => stringStep kind rest next .body
    | .escape =>
      match c, rest with
      | 'x', _ => stringStep kind rest next .hexFirst
      | 'u', _ =>
        if kind == .byteString then
          .error (.invalidLexeme, next, "Unicode escapes are forbidden in byte string literals")
        else stringStep kind rest next .unicodeBrace
      | '0', _ =>
        if kind == .cString then .error (.invalidLexeme, next, "NUL escape in C string literal")
        else stringStep kind rest next .body
      | '\r', '\n' :: _ => stringStep kind rest next .escape
      | '"', _ | '\'', _ | '\\', _ | 'n', _ | 'r', _ | 't', _ | '\n', _ =>
        stringStep kind rest next .body
      | _, _ => .error (.invalidLexeme, next, "invalid string escape")
    | .hexFirst =>
      if kind == .string && !('0' ≤ c && c ≤ '7') then
        .error (.invalidLexeme, next, "expected an octal digit in ASCII string escape")
      else
        match hexDigit c with
        | some digit => stringStep kind rest next (.hexLast digit)
        | none => .error (.invalidLexeme, next, "expected a hexadecimal digit in string escape")
    | .hexLast first =>
      if !(hexDigit c).isSome then
        .error (.invalidLexeme, next, "expected a hexadecimal digit in string escape")
      else if kind == .cString && first == 0 && c == '0' then
        .error (.invalidLexeme, next, "NUL escape in C string literal")
      else stringStep kind rest next .body
    | .unicodeBrace =>
      if c == '{' then stringStep kind rest next (.unicodeDigits 0 0)
      else .error (.invalidLexeme, next, "expected '{' in Unicode string escape")
    | .unicodeDigits count value =>
      if c == '_' && count > 0 then stringStep kind rest next state
      else if c == '}' && count > 0 && Char.isValidCharNat value then
        if kind == .cString && value == 0 then
          .error (.invalidLexeme, next, "NUL escape in C string literal")
        else stringStep kind rest next .body
      else
        match hexDigit c with
        | some digit =>
          if count < 6 then
            stringStep kind rest next (.unicodeDigits (count + 1) (value * 16 + digit))
          else .error (.invalidLexeme, next, "too many digits in Unicode string escape")
        | none => .error (.invalidLexeme, next, "invalid Unicode string escape")

private def hasClosingHashes : Nat → List Char → Bool
  | 0, _ => true
  | n + 1, '#' :: rest => hasClosingHashes n rest
  | _, _ => false

private def rawStringBody (kind : LiteralKind) (hashes : Nat) : List Char → Nat → ScanStep
  | [], width => .error (.invalidLexeme, width, "unterminated raw string literal")
  | '"' :: rest, width =>
    if hasClosingHashes hashes rest then
      finishString kind (rest.drop hashes) (width + 1 + hashes)
    else rawStringBody kind hashes rest (width + 1)
  | '\r' :: '\n' :: rest, width => rawStringBody kind hashes rest (width + 2)
  | '\r' :: _, width =>
    .error (.invalidLexeme, width + 1, "isolated carriage return in raw string literal")
  | c :: rest, width =>
    match stringBodyError kind c with
    | some message => .error (.invalidLexeme, width + 1, message)
    | none => rawStringBody kind hashes rest (width + 1)

private def rawStringStep (kind : LiteralKind) (rest : List Char) (width : Nat) : ScanStep :=
  let hashes := prefixWidth (· == '#') rest 0
  match rest.drop hashes with
  | '"' :: body =>
    let next := width + hashes + 1
    if hashes ≤ 255 then rawStringBody kind hashes body next
    else .error (.invalidLexeme, next, "raw string literals admit at most 255 opening hashes")
  | _ => .error (.invalidLexeme, width + hashes, "expected a quote after raw string opening hashes")

private def wordStep (first : Char) (rest : List Char) : ScanStep :=
  let width := prefixWidth isWordContinue rest 0
  let spelling := String.ofList (first :: rest.take width)
  let tail := rest.drop width
  match spelling, tail with
  | "r", '"' :: _ | "r", '#' :: '"' :: _ | "r", '#' :: '#' :: _ => rawStringStep .rawString tail width
  | "r", '#' :: c :: tail =>
    if isWordStart c then
      let nameWidth := prefixWidth isWordContinue tail 0
      let name := String.ofList (c :: tail.take nameWidth)
      if ["_", "crate", "self", "Self", "super"].contains name then
        .error (.invalidLexeme, nameWidth + 2, "invalid raw identifier")
      else .ok (.word true, nameWidth + 2)
    else if c.toNat > 127 && !isWhitespace c then
      .error (.unsupported, 2, "expected an identifier start after r#")
    else .error (.invalidLexeme, 1, "expected an identifier after r#")
  | "r", ['#'] => .error (.invalidLexeme, 1, "expected an identifier after r#")
  | "b", '"' :: body => stringStep .byteString body (width + 1) .body
  | "c", '"' :: body => stringStep .cString body (width + 1) .body
  | "br", '"' :: _ | "br", '#' :: _ => rawStringStep .rawByteString tail width
  | "cr", '"' :: _ | "cr", '#' :: _ => rawStringStep .rawCString tail width
  | _, '#' :: _ | _, '"' :: _ | _, '\'' :: _ =>
    .error (.unsupported, width + 1, "reserved identifier prefix")
  | _, _ => .ok (.word false, width)

private def lifetimeStep : List Char → ScanStep
  | [] => .error (.invalidLexeme, 0, "expected a lifetime name after the apostrophe")
  | c :: rest =>
    if isAsciiWordStart c then
      let width := prefixWidth (fun c => isAsciiWordStart c || c.isDigit) rest 1
      match rest.drop (width - 1) with
      | '#' :: _ =>
        .error (.unsupported, width + 1, "raw lifetimes and reserved lifetime prefixes are outside the source profile")
      | c :: _ =>
        if isWordContinue c then
          .error (.unsupported, width + 1, "only ASCII lifetimes are admitted after an apostrophe")
        else .ok (.lifetime, width)
      | _ => .ok (.lifetime, width)
    else if c.isDigit || c == '\\' || c == '\'' || (c.toNat > 127 && !isWhitespace c) then
      .error (.unsupported, 1, "only ASCII lifetimes are admitted after an apostrophe")
    else .error (.invalidLexeme, 0, "expected a lifetime name after the apostrophe")

-- Find the candidate's closing quote before validating the body. Rust stops
-- recovery at a slash or a line feed that is not followed by a closing quote.
private def charQuoteEnd : List Char → Nat → Nat × Bool
  | '\'' :: _, width => (width + 1, true)
  | '\n' :: '\'' :: _, width => (width + 2, true)
  | '/' :: _, width | '\n' :: _, width | [], width => (width, false)
  | '\\' :: _ :: rest, width => charQuoteEnd rest (width + 2)
  | _ :: rest, width => charQuoteEnd rest (width + 1)

private def validCharUnicodeEscape : List Char → Nat → Nat → Bool
  | ['}'], count, value => count > 0 && Char.isValidCharNat value
  | '_' :: rest, count, value => count > 0 && validCharUnicodeEscape rest count value
  | c :: rest, count, value =>
    match hexDigit c with
    | some digit => count < 6 && validCharUnicodeEscape rest (count + 1) (value * 16 + digit)
    | none => false
  | [], _, _ => false

private def charBodyError (byte : Bool) : List Char → Option String
  | ['\\', 'x', hi, lo] =>
    if !hi.isHexDigit || !lo.isHexDigit then some "expected two hexadecimal digits after \\x"
    else if !byte && hi > '7' then some "character literal \\x escape exceeds 0x7f"
    else none
  | '\\' :: 'u' :: '{' :: digits =>
    if byte then some "Unicode escapes are invalid in byte literals"
    else if validCharUnicodeEscape digits 0 0 then none
    else some "invalid Unicode scalar escape in character literal"
  | ['\\', c] =>
    if "'\"\\nrt0".contains c then none else some "invalid escape in single-quoted literal"
  | '\\' :: _ => some "invalid escape in single-quoted literal"
  | [c] =>
    if c == '\'' || c == '\r' || c == '\n' || c == '\t' then
      some "character must be escaped in single-quoted literal"
    else if byte && c.toNat > 127 then some "byte literal requires an ASCII character or byte escape"
    else none
  | _ => some "single-quoted literal must contain exactly one character"

private def charLiteralStep (byte : Bool) (body : List Char) (openerWidth : Nat) : ScanStep :=
  let (bodyWidth, closed) := match body with
    | c :: '\'' :: _ => if c != '\\' then (2, true) else charQuoteEnd body 0
    | _ => charQuoteEnd body 0
  let width := openerWidth + bodyWidth
  if !closed then .error (.invalidLexeme, width, "unterminated single-quoted literal")
  else if let some message := charBodyError byte (body.take (bodyWidth - 1)) then
    .error (.invalidLexeme, width, message)
  else
    let rest := body.drop bodyWidth
    if rest.head?.any isWordStart then
      .error (.unsupported, width + prefixWidth isWordContinue rest 0,
        "character and byte literal suffixes are outside the source profile")
    else .ok (.literal (if byte then .byteChar else .char), width)

private def apostropheStep (rest : List Char) : ScanStep :=
  match rest with
  | _ :: '\'' :: _ => charLiteralStep false rest 0
  | c :: tail =>
    -- Rust scans an identifier-like run here. A quote at its end makes it
    -- a malformed character literal, while a bare ASCII name is a lifetime.
    if isWordStart c || c.isDigit then
      let width := prefixWidth isWordContinue tail 1
      if (rest.drop width).head? == some '\'' then
        .error (.invalidLexeme, width + 1, "character literal must contain exactly one character")
      -- Raw, Unicode, and digit-starting lifetimes retain the profile's diagnostics.
      else lifetimeStep rest
    else charLiteralStep false rest 0
  | [] => lifetimeStep rest

private def numericSuffixWidth (rest : List Char) : Nat :=
  match rest with
  | c :: tail => if isWordStart c then prefixWidth isWordContinue tail 1 else 0
  | [] => 0

private def finishNumber (kind : Option String → RawKind) (rest : List Char) (width : Nat) :
    ScanStep :=
  let suffixWidth := numericSuffixWidth rest
  let suffix := if suffixWidth == 0 then none else some (String.ofList (rest.take suffixWidth))
  .ok (kind suffix, width + suffixWidth)

private def integerKind (base : IntegerBase) : Option String → RawKind
  | some suffix => .literal (.suffixedInteger base suffix)
  | none =>
    match base with
    | .decimal => .decimal
    | .binary => .literal .binary
    | .octal => .literal .octal
    | .hexadecimal => .literal .hexadecimal

-- A dot before another dot or a word start belongs to the next token.
private def startsFloatDot (afterDot : List Char) : Bool :=
  !afterDot.head?.any (fun c => c == '.' || isWordStart c)

private def decimalDigitOrSeparator (c : Char) : Bool := c.isDigit || c == '_'

private def decimalTail (kind : Option String → RawKind) (rest : List Char) (width : Nat) :
    ScanStep :=
  match rest with
  | 'e' :: body | 'E' :: body =>
    let signWidth := if body.head?.any (fun c => c == '+' || c == '-') then 1 else 0
    let digits := body.drop signWidth
    let digitWidth := prefixWidth decimalDigitOrSeparator digits 0
    let stop := width + 1 + signWidth + digitWidth
    let tail := digits.drop digitWidth
    if (digits.take digitWidth).any Char.isDigit then
      finishNumber (fun suffix => .literal (.decimalFloat suffix)) tail stop
    else
      .error (.invalidLexeme, stop + numericSuffixWidth tail, "expected at least one digit in exponent")
  | _ => finishNumber kind rest width

private def decimalStep (rest : List Char) : ScanStep :=
  let width := prefixWidth decimalDigitOrSeparator rest 0
  let tail := rest.drop width
  match tail with
  | '.' :: afterDot =>
    if startsFloatDot afterDot then
      let fractionWidth := prefixWidth decimalDigitOrSeparator afterDot 0
      if fractionWidth == 0 then .ok (.literal (.decimalFloat none), width + 1)
      else decimalTail (fun suffix => .literal (.decimalFloat suffix)) (afterDot.drop fractionWidth)
        (width + 1 + fractionWidth)
    else .ok (.decimal, width)
  | _ => decimalTail (integerKind .decimal) tail width

private def baseIntegerStep (radix : Nat) (base : IntegerBase) (body : List Char)
    (width : Nat) (hasDigit : Bool) : ScanStep :=
  let finish (tail : List Char) : ScanStep :=
    if !hasDigit then
      .error (.invalidLexeme, width, "expected at least one digit after the integer base prefix")
    else
      let reserved := match tail with
        -- Hexadecimal consumes e and E as digits. In binary and octal they start a reserved number.
        | 'e' :: _ | 'E' :: _ => true
        | '.' :: afterDot => startsFloatDot afterDot
        | _ => false
      if reserved then .error (.unsupported, width + 1, "base-prefixed floating-point forms are reserved")
      else finishNumber (integerKind base) tail width
  match body with
  | c :: rest =>
    if c == '_' then baseIntegerStep radix base rest (width + 1) hasDigit
    else if (hexDigit c).any (· < radix) then baseIntegerStep radix base rest (width + 1) true
    else if c.isDigit then
      .error (.invalidLexeme, width + 1, s!"invalid digit for a base {radix} integer literal")
    else finish body
  | [] => finish []

private def scanHead (first : Char) (rest : List Char) : ScanStep :=
  match first, rest with
  | '/', '/' :: body => commentStep (lineKind body) body (lineWidth body 1)
  | '/', '*' :: body =>
    match blockWidth body 1 1 with
    | some width => commentStep (blockKind body) body width
    | none => .error (.unterminatedComment, rest.length, "unterminated block comment")
  | '(', _ => .ok (.openDelim .paren, 0)
  | ')', _ => .ok (.closeDelim .paren, 0)
  | '[', _ => .ok (.openDelim .bracket, 0)
  | ']', _ => .ok (.closeDelim .bracket, 0)
  | '{', _ => .ok (.openDelim .brace, 0)
  | '}', _ => .ok (.closeDelim .brace, 0)
  | '\'', _ => apostropheStep rest
  | 'b', '\'' :: body => charLiteralStep true body 1
  | '"', _ => stringStep .string rest 0 .body
  | '#', '#' :: _ | '#', '"' :: _ => .error (.unsupported, 1, "reserved Rust 2024 guard")
  | '0', 'b' :: body => baseIntegerStep 2 .binary body 1 false
  | '0', 'o' :: body => baseIntegerStep 8 .octal body 1 false
  | '0', 'x' :: body => baseIntegerStep 16 .hexadecimal body 1 false
  | c, _ =>
    if isWhitespace c then .ok (.whitespace, prefixWidth isWhitespace rest 0)
    else if isWordStart c then wordStep c rest
    else if c.isDigit then decimalStep rest
    else if "+-*/%^!&|=<>@.,;:#$?~".contains c then .ok (.punct c, 0)
    else if c.toNat == 0xfeff then .error (.unsupported, 0, "byte order marks are outside the source profile")
    else if c.toNat > 127 then .error (.unsupported, 0, "non-ASCII source token")
    else .error (.invalidLexeme, 0, "unrecognized source character")

private def startsInnerAttribute : List Char → Bool
  | '[' :: _ => true
  | c :: rest =>
    match scanHead c rest with
    | .ok (.whitespace, width) | .ok (.lineComment, width) | .ok (.blockComment, width) =>
      startsInnerAttribute (rest.drop width)
    | _ => false
  | [] => false
termination_by chars => chars.length
decreasing_by simp [List.length_drop]; omega

private def isShebang : List Char → Bool
  | '#' :: '!' :: body => !startsInnerAttribute body
  | _ => false

private def scan (remaining : List Char) (offset : Nat) (reversed : List Lexeme) :
    Except Diagnostic (List Lexeme) :=
  match remaining with
  | [] => .ok reversed.reverse
  | c :: rest =>
    match scanHead c rest with
    | .ok (kind, width) =>
      let text := String.ofList (c :: rest.take width)
      let stop := offset + text.utf8ByteSize
      scan (rest.drop width) stop (⟨⟨offset, stop⟩, kind, text⟩ :: reversed)
    | .error (code, width, message) =>
      let text := String.ofList (c :: rest.take width)
      .error ⟨.lex, code, ⟨offset, offset + text.utf8ByteSize⟩, none, message⟩
termination_by remaining.length
decreasing_by simp [List.length_drop]; omega

/-- Scan the Rust 2024 v1 source fragment, retaining exact spelling and UTF-8
byte spans. This profile admits Rust whitespace, comments, words and raw
identifiers using Unicode 16.0.0 XID properties and the Rust Reference's
underscore and joiner rules, ordinary ASCII lifetimes, numeric literals,
cooked and raw forms of ordinary, byte and C strings, punctuation, and
physical delimiters. BOMs and shebangs are
unsupported. Identifier spellings retain raw markers and canonically equivalent
spellings verbatim.

Cooked strings admit line breaks, simple escapes, and backslash-newline
continuations. Hex escapes `\xNN` range from `00` to `7f` in ordinary strings
and from `00` to `ff` in byte and C strings, subject to the C string NUL check.
Both byte string forms require ASCII body characters, and cooked byte strings
reject `\u{...}`. Ordinary and C strings admit direct Unicode, and their cooked
forms also admit Unicode scalar escapes. Both C string forms reject direct NUL.
Cooked C strings also reject `\0`, `\x00`, and any Unicode escape for U+0000.

Raw strings admit 0–255 opening hashes and close at the first quote followed
by that many hashes. Extra closing hashes are scanned as subsequent input.
`r#identifier` starts a raw identifier, whereas `br#` and `cr#` commit to a
raw string opener. Backslashes are literal in all raw bodies. Isolated CR is
rejected in strings (including continuation whitespace) and doc comments.
The input is a Lean `String` in UTF-8. Spelling retains prefixes, quotes, hash
markers, escapes, and original CRLF without source normalization or transcoding.
Rust normalizes CRLF before tokenization.

All six forms accept an immediately adjacent identifier or keyword suffix
under the same XID rules as words. A lone `_` is invalid, and U+200C and U+200D
are excluded by the profile's Reference-based identifier rules. The literal
kind identifies the string form and the spelling and span include the suffix.
This is a lexical contract. Rust 1.85.0 Edition 2024 admits arbitrary identifier
suffixes in macro payloads and rejects them in literal expressions. The scanner
validates the body in either case and produces opaque literals without decoding
values or interpreting suffixes.

The lexical reference is the pinned Rust 1.85.0 Reference on
[identifiers](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/identifiers.md),
[strings](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#string-literals)
including [raw strings](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#raw-string-literals),
[byte strings](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#byte-string-literals),
[C strings](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#c-string-literals),
[suffixes](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#suffixes),
[input format](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/input-format.md),
and [comments](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/comments.md).

Decimal integers and `0b`, `0o`, and `0x` integers admit digit separators.
A base prefix requires a digit of its radix. A missing digit is diagnosed over
the prefix and any underscores. An out-of-range decimal digit is diagnosed
through that digit. A dot before another dot, an underscore, or an XID start
remains punctuation. Other dots after an integer body start a float form,
which is reserved for base-prefixed integers. Binary and octal exponent forms
are also reserved.

Decimal float spellings have a dot, an exponent, or both. An exponent starts
with `e` or `E`, allows a sign, and requires a decimal digit among its digits
and underscores. A missing exponent digit is diagnosed over the malformed
literal, including any adjacent suffix. A trailing-dot float has no suffix.
Other numeric tokens admit an adjacent non-raw identifier or keyword
suffix using the profile's XID rules. The scanner retains both the full
spelling and the suffix without interpreting either. For example, `1f32` is an
integer-shaped token and `1.0f32` is a float-shaped token. Expression suffix and
type validation belongs to the expression language.
See the pinned Reference on [number literals](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#number-literals).

The profile admits unsuffixed [character](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#character-literals)
and [byte](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#byte-literals)
literals. The character body is one Unicode scalar or one escape. Direct byte
bodies are ASCII, and `\x` escapes range through `7f` for characters and `ff`
for bytes. LF, CR, and tab require escapes. The scanner checks bodies at the
lexing phase, as Rust's parser-facing lexer does after its low-level token
recognition. Rust accepts identifier suffixes other than bare `_` in macro
token input and rejects suffixes on character and byte expressions and
patterns. This source profile rejects all such suffixes during lexing pending
suffix support. Grouping preserves the original spelling. No character or byte
expression AST is added by this slice.
-/
public def lex (source : String) : Except Diagnostic RawStream :=
  let chars := source.toList
  if isShebang chars then
    .error ⟨.lex, .unsupported, ⟨0, 2⟩, none, "shebangs are outside the source profile"⟩
  else
    (scan chars 0 []).map fun lexemes => ⟨.rust2024V1, source.utf8ByteSize, lexemes⟩

end Silmaril.Languages.Rust
