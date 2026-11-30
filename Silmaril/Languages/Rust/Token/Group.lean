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
    | .punct c =>
      collect eofByte rest (.leaf span (.punct c (punctSpacing span rest)) :: reversed) pending
    | .lifetime =>
      let splitByte := span.startByte + 1
      let apostrophe := TokenTree.leaf ⟨span.startByte, splitByte⟩ (.punct '\'' .joint)
      let name := TokenTree.leaf ⟨splitByte, span.endByte⟩ (.word (text.drop 1).toString)
      collect eofByte rest (name :: apostrophe :: reversed) pending
    | .whitespace | .lineComment | .blockComment => collect eofByte rest reversed pending
    | .docComment =>
      .error ⟨.group, .unsupported, span, none, "doc comments are outside the source profile"⟩

/-- Group the physical delimiters and project the significant leaves of a raw
source stream. The raw neighbors determine punctuation spacing, so trivia and
delimiters interrupt joint punctuation and the `&` in `&'a` is alone. -/
public def group (raw : RawStream) : Except Diagnostic TokenStream :=
  (collect raw.eofByte raw.lexemes [] []).map fun trees => ⟨raw.profile, raw.eofByte, trees⟩

end Silmaril.Languages.Rust
