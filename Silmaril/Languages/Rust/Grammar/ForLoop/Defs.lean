module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Body.Tail.Defs

/-!
# Checked legacy for loops

The iterator uses the bare-name, unit, and ordinary borrow vocabulary of
the checked block tail, with a brace group as its boundary. The body uses
the checked declaration sequence and ending grammar. Labels preserve their
grouped spelling and punctuation. All names remain unresolved.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- The grouped label name uses the identifier rules and excludes a hash
from the decoded name. The loop AST retains the written spelling. -/
abbrev ForLabelName (span : Span) (spelling : String) : Prop :=
  ∃ name, FnTypeParamIdent span spelling name ∧ name.text.toList.contains '#' = false

/-- An optional established loop label followed by the written `for` token. -/
inductive ForStart : List TokenTree → Option LoopLabel → Span → List TokenTree → Prop where
  | plain {keyword : Span} {rest : List TokenTree} :
      ForStart (.leaf keyword (.word "for") :: rest) none keyword rest
  | labeled {apostrophe name colon keyword : Span} {spelling : String}
      {spacing : Spacing} {rest : List TokenTree} :
      ForLabelName name spelling →
      ForStart (.leaf apostrophe (.punct '\'' .joint) :: .leaf name (.word spelling) ::
        .leaf colon (.punct ':' spacing) :: .leaf keyword (.word "for") :: rest)
        (some ⟨⟨apostrophe, name, spelling⟩, colon⟩) keyword rest

/-- The first remaining sibling is the complete brace group. The iterator
leaves that group, its children, and all later siblings untouched. -/
inductive ForIteratorPrefix : List TokenTree → Expr → List TokenTree → Nat → Prop where
  | beforeBrace {trees children suffix : List TokenTree} {iterator : Expr} {depth : Nat}
      {openBrace closeBrace : Span} :
      LetBodyTailExpr trees iterator depth →
      ForIteratorPrefix (trees ++ .group .brace openBrace closeBrace children :: suffix)
        iterator (.group .brace openBrace closeBrace children :: suffix) depth

/-- The start of the full loop includes its label when one is written. -/
def forLoopStartByte (label : Option LoopLabel) (keyword : Span) : Nat :=
  label.elim keyword.startByte (·.name.apostropheSpan.startByte)

/-- The legacy identifier carrier and additive pattern carrier share one
source header and body. -/
def forLoopAST (label : Option LoopLabel) (keyword : Span) (pattern : Pattern) (inSpan : Span)
    (iterator : Expr) (openBrace closeBrace : Span) (body : Block) : Expr :=
  let span : Span := ⟨forLoopStartByte label keyword, closeBrace.endByte⟩
  match pattern with
  | .ident name => .forExpr span label keyword name inSpan iterator openBrace closeBrace body
  | pattern => .forPattern span label keyword pattern inSpan iterator openBrace closeBrace body

/-- Sufficient fuel at the atom layer. The header pattern, iterator and
body use the same child budget, and the iterator needs depth plus two. -/
def forLoopAtomFuel (pattern : Pattern) (iteratorDepth : Nat) (entries : List LetBodyEntry)
    (ending : LetBodyEnding) : Nat :=
  max (patternWeight pattern)
    (max (iteratorDepth + 2) (initializedLetBodyWithTailFuel entries ending)) + 1

/-- A complete loop atom with exact metadata, body and outer siblings. -/
inductive ForLoopPrefix : List TokenTree → Expr → List TokenTree → Nat → Prop where
  | loop {trees patternInput iteratorInput children suffix : List TokenTree}
      {label : Option LoopLabel} {keyword inSpan openBrace closeBrace : Span}
      {pattern : Pattern} {iterator : Expr} {depth : Nat}
      {entries : List LetBodyEntry} {ending : LetBodyEnding} :
      ForStart trees label keyword patternInput →
      ForPatternHead patternInput pattern inSpan iteratorInput →
      ForIteratorPrefix iteratorInput iterator (.group .brace openBrace closeBrace children :: suffix) depth →
      InitializedLetBodyWithTail closeBrace.startByte children entries ending →
      ForLoopPrefix trees
        (forLoopAST label keyword pattern inSpan iterator openBrace closeBrace
          (.mk ⟨openBrace.startByte, closeBrace.endByte⟩
            (entries.map (·.statement) ++ ending.statements) ending.tailExpr))
        suffix (forLoopAtomFuel pattern depth entries ending)

/-- The legacy whole-expression prefix stops at EOF or a written semicolon.
The atom relation has no restriction on outer siblings. -/
inductive ForExpressionBoundary : List TokenTree → Prop where
  | eof : ForExpressionBoundary []
  | semicolon {span : Span} {spacing : Spacing} {suffix : List TokenTree} :
      ForExpressionBoundary (.leaf span (.punct ';' spacing) :: suffix)

end Silmaril.Languages.Rust.Grammar
