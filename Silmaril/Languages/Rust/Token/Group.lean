module

public import Silmaril.Languages.Rust.Token.Defs
-- Grouping is a producer of the privately constructed token stream.
import all Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust

private structure OpenGroup where
  delim : Delimiter
  span : Span
  parentReversed : List TokenTree

private def punctSpacing (span : Span) : List Lexeme → Spacing
  | ⟨next, .punct _, _⟩ :: _ => if span.endByte = next.startByte then .joint else .alone
  | _ => .alone

private def quoteDocBody : List Char → String → String
  | [], out => out.push '"'
  | '\r' :: '\n' :: rest, out | '\n' :: rest, out => quoteDocBody rest (out ++ "\\n")
  | '"' :: rest, out => quoteDocBody rest (out ++ "\\\"")
  | '\\' :: rest, out => quoteDocBody rest (out ++ "\\\\")
  | '\t' :: rest, out => quoteDocBody rest (out ++ "\\t")
  | '\x00' :: rest, out => quoteDocBody rest (out ++ "\\0")
  | c :: rest, out => quoteDocBody rest (out.push c)

/-- Prepend a doc attribute in reverse order for the grouping accumulator.
The scanner has already classified the comment and checked its boundaries. -/
private def pushDocAttribute (span : Span) (text : String) (reversed : List TokenTree) :
    List TokenTree :=
  let chars := text.toList
  let body := chars.drop 3
  let body := if chars[1]? == some '*' then body.take (body.length - 2) else body
  let spelling := quoteDocBody body "\""
  let attr := TokenTree.group .bracket span span
    [.leaf span (.word "doc"), .leaf span (.punct '=' .alone), .leaf span (.literal .string spelling)]
  let pound := TokenTree.leaf span (.punct '#' .alone)
  if chars[2]? == some '!' then
    attr :: .leaf span (.punct '!' .alone) :: pound :: reversed
  else attr :: pound :: reversed

private def collect (eofByte : Nat) (lexemes : List Lexeme) (reversed : List TokenTree)
    (pending : List OpenGroup) : Except Diagnostic (List TokenTree) :=
  match lexemes with
  | [] =>
    match pending with
    | [] => .ok reversed.reverse
    | frame :: _ =>
      .error ⟨.group, .unclosedGroup, ⟨eofByte, eofByte⟩, some frame.span, "unclosed delimiter"⟩
  | ⟨span, kind, text⟩ :: rest =>
    match kind with
    | .openDelim delim => collect eofByte rest [] (⟨delim, span, reversed⟩ :: pending)
    | .closeDelim delim =>
      match pending with
      | [] => .error ⟨.group, .unexpectedClose, span, none, "unexpected closing delimiter"⟩
      | frame :: parents =>
        if frame.delim = delim then
          let tree := TokenTree.group delim frame.span span reversed.reverse
          collect eofByte rest (tree :: frame.parentReversed) parents
        else .error ⟨.group, .mismatchedClose, span, some frame.span, "mismatched closing delimiter"⟩
    | .word _ => collect eofByte rest (.leaf span (.word text) :: reversed) pending
    | .decimal => collect eofByte rest (.leaf span (.decimal text) :: reversed) pending
    | .literal kind => collect eofByte rest (.leaf span (.literal kind text) :: reversed) pending
    | .punct c =>
      collect eofByte rest (.leaf span (.punct c (punctSpacing span rest)) :: reversed) pending
    | .lifetime =>
      let splitByte := span.startByte + 1
      let apostrophe := TokenTree.leaf ⟨span.startByte, splitByte⟩ (.punct '\'' .joint)
      let name := TokenTree.leaf ⟨splitByte, span.endByte⟩ (.word (text.drop 1).toString)
      collect eofByte rest (name :: apostrophe :: reversed) pending
    | .whitespace | .lineComment | .blockComment => collect eofByte rest reversed pending
    | .docComment =>
      collect eofByte rest (pushDocAttribute span text reversed) pending

/-- Group the physical delimiters and project the significant leaves of a raw
source stream. The raw neighbors determine punctuation spacing, so trivia and
delimiters interrupt joint punctuation and the `&` in `&'a` is alone.

An outer doc comment projects to `#` and a bracket group containing `doc`, `=`,
and a string literal. An inner doc comment adds `!` between `#` and the group.
Generated punctuation is alone. Every generated token, including both bracket
endpoints, uses the comment's full original byte range.

The generated string preserves the body after stripping the three-character
opener and, for block comments, the closing delimiter. CRLF becomes LF.
Quotes, backslashes, LF, tabs and NUL are escaped; other characters remain
verbatim. This produces a deterministic ordinary string spelling. -/
public def group (raw : RawStream) : Except Diagnostic TokenStream :=
  (collect raw.eofByte raw.lexemes [] []).map fun trees => ⟨raw.profile, raw.eofByte, trees⟩

end Silmaril.Languages.Rust
