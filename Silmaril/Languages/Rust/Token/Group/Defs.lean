module

public import Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust

/-- Scan raw kinds with the most recent physical opener at the head of the stack.
A close must match and pop that opener. `none` signals an unexpected or mismatched
close, and the final stack records any unclosed openers. All other raw kinds leave
the stack alone, including preamble trivia, doc comments and lifetimes. -/
@[expose] public def scanPhysicalDelimiters : List RawKind → List Delimiter → Option (List Delimiter)
  | [], stack => some stack
  | .openDelim delim :: rest, stack => scanPhysicalDelimiters rest (delim :: stack)
  | .closeDelim _ :: _, [] => none
  | .closeDelim delim :: rest, opener :: stack =>
    if opener = delim then scanPhysicalDelimiters rest stack else none
  | _ :: rest, stack => scanPhysicalDelimiters rest stack

/-- Read a physical literal as a spanned leaf. Legacy decimals map to
`.decimal` leaves and all other literals retain their `LiteralKind`. -/
@[expose] public def Lexeme.literalLeaf? (lexeme : Lexeme) : Option (Span × Leaf) :=
  match lexeme.kind with
  | .decimal => some (lexeme.span, .decimal lexeme.text)
  | .literal kind => some (lexeme.span, .literal kind lexeme.text)
  | _ => none

mutual
  /-- Read the literal leaves of a tree, including strings generated from doc comments. -/
  @[expose] public def TokenTree.literalLeaves : TokenTree → List (Span × Leaf)
    | .leaf span token =>
      match token with
      | .decimal _ | .literal _ _ => [(span, token)]
      | _ => []
    | .group _ _ _ children => literalLeavesIn children
  termination_by structural tree => tree

  /-- Read the literal leaves of a forest in left-to-right order, descending
  into each group at its position. -/
  @[expose] public def TokenTree.literalLeavesIn : List TokenTree → List (Span × Leaf)
    | [] => []
    | tree :: rest => tree.literalLeaves ++ literalLeavesIn rest
  termination_by structural trees => trees
end

/-- A punctuation mark is joint exactly before a byte-adjacent raw punctuation
mark. In particular, a raw lifetime is not a punctuation mark at this seam. -/
public inductive JointRawPunctuation (span : Span) : List Lexeme → Prop where
  | adjacent {next : Span} {c : Char} {text : String} {rest : List Lexeme}
      (touches : span.endByte = next.startByte) :
      JointRawPunctuation span (⟨next, .punct c, text⟩ :: rest)

namespace Grouping

/-- The quoted suffix of a doc string, specified in source order. CRLF is one
line break and an isolated CR is preserved. -/
@[expose] public def docQuotedTail : List Char → String
  | [] => "\""
  | '\r' :: '\n' :: rest | '\n' :: rest => "\\n" ++ docQuotedTail rest
  | '"' :: rest => "\\\"" ++ docQuotedTail rest
  | '\\' :: rest => "\\\\" ++ docQuotedTail rest
  | '\t' :: rest => "\\t" ++ docQuotedTail rest
  | '\x00' :: rest => "\\0" ++ docQuotedTail rest
  | c :: rest => String.singleton c ++ docQuotedTail rest

/-- Exact synthetic attribute trees. The opener's third character selects
inner/outer; block comments strip the closing `*/` as well as the opener. -/
@[expose] public def docAttribute (span : Span) (text : String) : List TokenTree :=
  let chars := text.toList
  let body := chars.drop 3
  let body := if chars[1]? == some '*' then body.take (body.length - 2) else body
  let bang := if chars[2]? == some '!' then [.leaf span (.punct '!' .alone)] else []
  [.leaf span (.punct '#' .alone)] ++ bang ++
    [.group .bracket span span [.leaf span (.word "doc"), .leaf span (.punct '=' .alone),
      .leaf span (.literal .string ("\"" ++ docQuotedTail body))]]

/-- A single non-delimiter raw lexeme at its original right-hand context.
The empty output rules are precisely the trivia dropped by grouping. -/
public inductive Projects : Lexeme → List Lexeme → List TokenTree → Prop where
  | word {s t rest raw} : Projects ⟨s, .word raw, t⟩ rest [.leaf s (.word t)]
  | decimal {s t rest} : Projects ⟨s, .decimal, t⟩ rest [.leaf s (.decimal t)]
  | literal {s k t rest} : Projects ⟨s, .literal k, t⟩ rest [.leaf s (.literal k t)]
  | joint {s c t rest} (h : JointRawPunctuation s rest) :
      Projects ⟨s, .punct c, t⟩ rest [.leaf s (.punct c .joint)]
  | alone {s c t rest} (h : ¬ JointRawPunctuation s rest) :
      Projects ⟨s, .punct c, t⟩ rest [.leaf s (.punct c .alone)]
  | lifetime {s t rest} : Projects ⟨s, .lifetime, t⟩ rest
      [.leaf ⟨s.startByte, s.startByte + 1⟩ (.punct '\'' .joint),
       .leaf ⟨s.startByte + 1, s.endByte⟩ (.word (t.drop 1).toString)]
  | whitespace {s t rest} : Projects ⟨s, .whitespace, t⟩ rest []
  | lineComment {s t rest} : Projects ⟨s, .lineComment, t⟩ rest []
  | blockComment {s t rest} : Projects ⟨s, .blockComment, t⟩ rest []
  | bom {s t rest} : Projects ⟨s, .bom, t⟩ rest []
  | shebang {s t rest} : Projects ⟨s, .shebang, t⟩ rest []
  | doc {s t rest} : Projects ⟨s, .docComment, t⟩ rest (docAttribute s t)

/-- A physical opener and the completed siblings before it, in source order. -/
public structure Frame where
  delim : Delimiter
  span : Span
  siblings : List TokenTree

/-- Declarative grouping with forward-order siblings at each nesting level.
A physical close wraps exactly the current children before continuing at the
parent. The first ill-formed physical delimiter fixes the diagnostic. -/
public inductive Run (eof : Nat) :
    List Lexeme → List TokenTree → List Frame → Except Diagnostic (List TokenTree) → Prop where
  | done {siblings} : Run eof [] siblings [] (.ok siblings)
  | unclosed {siblings frame parents} : Run eof [] siblings (frame :: parents)
      (.error ⟨.group, .unclosedGroup, ⟨eof, eof⟩, some frame.span, "unclosed delimiter"⟩)
  | opening {d s t rest siblings parents result}
      (tail : Run eof rest [] (⟨d, s, siblings⟩ :: parents) result) :
      Run eof (⟨s, .openDelim d, t⟩ :: rest) siblings parents result
  | closing {d s t openSpan rest siblings children parents result}
      (tail : Run eof rest (siblings ++ [.group d openSpan s children]) parents result) :
      Run eof (⟨s, .closeDelim d, t⟩ :: rest) children (⟨d, openSpan, siblings⟩ :: parents) result
  | unexpected {d s t rest siblings} : Run eof (⟨s, .closeDelim d, t⟩ :: rest) siblings []
      (.error ⟨.group, .unexpectedClose, s, none, "unexpected closing delimiter"⟩)
  | mismatch {opener closer s t openSpan rest siblings children parents} (h : opener ≠ closer) :
      Run eof (⟨s, .closeDelim closer, t⟩ :: rest) children (⟨opener, openSpan, siblings⟩ :: parents)
        (.error ⟨.group, .mismatchedClose, s, some openSpan, "mismatched closing delimiter"⟩)
  | project {lexeme rest trees siblings parents result} (head : Projects lexeme rest trees)
      (tail : Run eof rest (siblings ++ trees) parents result) :
      Run eof (lexeme :: rest) siblings parents result

end Grouping

end Silmaril.Languages.Rust
