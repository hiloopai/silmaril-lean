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

private def wordStep (first : Char) (rest : List Char) : ScanStep :=
  let width := prefixWidth isWordContinue rest 0
  let spelling := String.ofList (first :: rest.take width)
  match spelling, rest.drop width with
  | "r", '#' :: '#' :: _ | "r", '#' :: '"' :: _ =>
    .error (.unsupported, 2, "raw string literals are outside the source profile")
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
  | "r", '"' :: _ | "b", '"' :: _ | "br", '"' :: _ | "c", '"' :: _ | "cr", '"' :: _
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
  | '/', '/' :: body => .ok (lineKind body, lineWidth body 1)
  | '/', '*' :: body =>
    match blockWidth body 1 1 with
    | some width => .ok (blockKind body, width)
    | none => .error (.unterminatedComment, rest.length, "unterminated block comment")
  | '(', _ => .ok (.openDelim .paren, 0)
  | ')', _ => .ok (.closeDelim .paren, 0)
  | '[', _ => .ok (.openDelim .bracket, 0)
  | ']', _ => .ok (.closeDelim .bracket, 0)
  | '{', _ => .ok (.openDelim .brace, 0)
  | '}', _ => .ok (.closeDelim .brace, 0)
  | '\'', _ => lifetimeStep rest
  | '"', _ => .error (.unsupported, 0, "string literals are outside the source profile")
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
digit separators), punctuation, and physical delimiters. Doc comments reach
grouping as raw lexemes. BOMs and shebangs are rejected; CRLF stays in the source.
-/
public def lex (source : String) : Except Diagnostic RawStream :=
  let chars := source.toList
  if isShebang chars then
    .error ⟨.lex, .unsupported, ⟨0, 2⟩, none, "shebangs are outside the source profile"⟩
  else
    (scan chars 0 []).map fun lexemes => ⟨.rust2024V1, source.utf8ByteSize, lexemes⟩

end Silmaril.Languages.Rust
