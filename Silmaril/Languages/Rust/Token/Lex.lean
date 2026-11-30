module

public import Silmaril.Languages.Rust.Token.Defs
-- The scanner is a producer of the privately constructed raw stream.
import all Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust

private def isWhitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0x200e || n == 0x200f ||
    n == 0x2028 || n == 0x2029

private def isWordStart (c : Char) : Bool := c.isAlpha || c == '_'

private def isWordContinue (c : Char) : Bool := isWordStart c || c.isDigit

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
  | hexLast
  | unicodeBrace
  | unicodeDigits (count value : Nat)

private def finishString (kind : LiteralKind) (rest : List Char) (width : Nat) : ScanStep :=
  match rest with
  | c :: _ =>
    if isWordStart c then
      .error (.unsupported, width + prefixWidth isWordContinue rest 0,
        "string literal suffixes are outside the source profile")
    else .ok (.literal kind, width)
  | [] => .ok (.literal kind, width)

-- Validation counts source characters and leaves escape interpretation to consumers.
private def stringStep : List Char → Nat → StringState → ScanStep
  | [], width, _ => .error (.invalidLexeme, width, "unterminated string literal")
  | c :: rest, width, state =>
    let next := width + 1
    match state with
    | .body =>
      match c, rest with
      | '"', _ => finishString .string rest next
      | '\\', _ => stringStep rest next .escape
      | '\r', '\n' :: _ => stringStep rest next .body
      | '\r', _ => .error (.invalidLexeme, next, "isolated carriage return in string literal")
      | _, _ => stringStep rest next .body
    | .escape =>
      match c, rest with
      | 'x', _ => stringStep rest next .hexFirst
      | 'u', _ => stringStep rest next .unicodeBrace
      | '\r', '\n' :: _ => stringStep rest next .escape
      | '"', _ | '\'', _ | '\\', _ | 'n', _ | 'r', _ | 't', _ | '0', _ | '\n', _ =>
        stringStep rest next .body
      | _, _ => .error (.invalidLexeme, next, "invalid string escape")
    | .hexFirst =>
      if '0' ≤ c && c ≤ '7' then stringStep rest next .hexLast
      else .error (.invalidLexeme, next, "expected an octal digit in ASCII string escape")
    | .hexLast =>
      if (hexDigit c).isSome then stringStep rest next .body
      else .error (.invalidLexeme, next, "expected a hexadecimal digit in ASCII string escape")
    | .unicodeBrace =>
      if c == '{' then stringStep rest next (.unicodeDigits 0 0)
      else .error (.invalidLexeme, next, "expected '{' in Unicode string escape")
    | .unicodeDigits count value =>
      if c == '_' && count > 0 then stringStep rest next state
      else if c == '}' && count > 0 && Char.isValidCharNat value then stringStep rest next .body
      else
        match hexDigit c with
        | some digit =>
          if count < 6 then stringStep rest next (.unicodeDigits (count + 1) (value * 16 + digit))
          else .error (.invalidLexeme, next, "too many digits in Unicode string escape")
        | none => .error (.invalidLexeme, next, "invalid Unicode string escape")

private def hasClosingHashes : Nat → List Char → Bool
  | 0, _ => true
  | n + 1, '#' :: rest => hasClosingHashes n rest
  | _, _ => false

private def rawStringBody (hashes : Nat) : List Char → Nat → ScanStep
  | [], width => .error (.invalidLexeme, width, "unterminated raw string literal")
  | '"' :: rest, width =>
    if hasClosingHashes hashes rest then
      finishString .rawString (rest.drop hashes) (width + 1 + hashes)
    else rawStringBody hashes rest (width + 1)
  | '\r' :: '\n' :: rest, width => rawStringBody hashes rest (width + 2)
  | '\r' :: _, width =>
    .error (.invalidLexeme, width + 1, "isolated carriage return in raw string literal")
  | _ :: rest, width => rawStringBody hashes rest (width + 1)

private def rawStringStep (rest : List Char) : ScanStep :=
  let hashes := prefixWidth (· == '#') rest 0
  match rest.drop hashes with
  | '"' :: body =>
    if hashes ≤ 255 then rawStringBody hashes body (hashes + 1)
    else .error (.invalidLexeme, hashes + 1, "raw string literals admit at most 255 opening hashes")
  | _ => .error (.invalidLexeme, hashes, "expected a quote after raw string opening hashes")

private def wordStep (first : Char) (rest : List Char) : ScanStep :=
  let width := prefixWidth isWordContinue rest 0
  let spelling := String.ofList (first :: rest.take width)
  match spelling, rest.drop width with
  | "r", '"' :: _ | "r", '#' :: '"' :: _ | "r", '#' :: '#' :: _ => rawStringStep rest
  | "r", '#' :: c :: tail =>
    if isWordStart c then
      let nameWidth := prefixWidth isWordContinue tail 0
      let name := String.ofList (c :: tail.take nameWidth)
      if ["_", "crate", "self", "Self", "super"].contains name then
        .error (.invalidLexeme, nameWidth + 2, "invalid raw identifier")
      else .ok (.word true, nameWidth + 2)
    else if c.toNat > 127 && !isWhitespace c then
      .error (.unsupported, 2, "non-ASCII identifiers are outside the source profile")
    else .error (.invalidLexeme, 1, "expected an identifier after r#")
  | "r", ['#'] => .error (.invalidLexeme, 1, "expected an identifier after r#")
  | "b", '"' :: _ | "br", '"' :: _ | "c", '"' :: _ | "cr", '"' :: _
  | "br", '#' :: _ | "cr", '#' :: _ | "b", '\'' :: _ =>
    .error (.unsupported, width + 1, "prefixed literals are outside the source profile")
  | _, '#' :: _ | _, '"' :: _ | _, '\'' :: _ =>
    .error (.unsupported, width + 1, "reserved identifier prefix")
  | _, _ => .ok (.word false, width)

private def lifetimeStep : List Char → ScanStep
  | [] => .error (.invalidLexeme, 0, "expected a lifetime name after the apostrophe")
  | c :: rest =>
    if isWordStart c then
      let width := prefixWidth isWordContinue rest 1
      match rest.drop (width - 1) with
      | '\'' :: _ => .error (.unsupported, width + 1, "character literals are outside the source profile")
      | '#' :: _ =>
        .error (.unsupported, width + 1, "raw lifetimes and reserved lifetime prefixes are outside the source profile")
      | _ => .ok (.lifetime, width)
    else if c.isDigit || c == '\\' || c == '\'' || (c.toNat > 127 && !isWhitespace c) then
      .error (.unsupported, 1, "only ASCII lifetimes are admitted after an apostrophe")
    else .error (.invalidLexeme, 0, "expected a lifetime name after the apostrophe")

private def decimalStep (rest : List Char) : ScanStep :=
  let width := prefixWidth (fun c => c.isDigit || c == '_') rest 0
  match rest.drop width with
  | '.' :: c :: _ =>
    if c == '.' || isWordStart c then .ok (.decimal, width)
    else .error (.unsupported, width + 1, "floating-point literals are outside the source profile")
  | ['.'] => .error (.unsupported, width + 1, "floating-point literals are outside the source profile")
  | c :: tail =>
    if isWordStart c then
      let suffixWidth := prefixWidth isWordContinue tail 1
      .error (.unsupported, width + suffixWidth, "only unsuffixed decimal integers are admitted")
    else .ok (.decimal, width)
  | [] => .ok (.decimal, width)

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
  | '\'', _ => lifetimeStep rest
  | '"', _ => stringStep rest 0 .body
  | '#', '#' :: _ | '#', '"' :: _ => .error (.unsupported, 1, "reserved Rust 2024 guard")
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
byte spans. This profile admits Rust whitespace, comments, ASCII words and raw
identifiers, ordinary ASCII lifetimes, unsuffixed decimal integers (including
digit separators), unsuffixed ordinary and raw strings, punctuation, and physical
delimiters. Ordinary strings admit direct Unicode and line breaks, quote and ASCII
escapes, Unicode scalar escapes, and backslash-newline continuations. Raw strings
admit 0–255 opening hashes and close at the first quote followed by that many
hashes. Extra closing hashes are scanned as subsequent input. Raw bodies admit
Unicode and controls other than isolated CR, and backslashes are literal.
String spelling retains quotes, raw hash markers, escapes, and original CRLF
(Rust normalizes CRLF before tokenization). Isolated CR is rejected in strings
(including continuation whitespace) and doc comments. String suffixes, byte
and C string forms, BOMs and shebangs are unsupported. An adjacent ASCII word
is diagnosed as a suffix. Non-ASCII token starts remain outside the source profile.

The lexical reference is the pinned Rust 1.85.0 Reference on
[strings](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#string-literals)
including [raw strings](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md#raw-string-literals),
and [comments](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/comments.md).
-/
public def lex (source : String) : Except Diagnostic RawStream :=
  let chars := source.toList
  if isShebang chars then
    .error ⟨.lex, .unsupported, ⟨0, 2⟩, none, "shebangs are outside the source profile"⟩
  else
    (scan chars 0 []).map fun lexemes => ⟨.rust2024V1, source.utf8ByteSize, lexemes⟩

end Silmaril.Languages.Rust
