module

public import Silmaril.Languages.Rust.Syntax.Supertrait.Defs
public import Silmaril.Languages.Rust.Grammar.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Grammar.Generics
public import Silmaril.Languages.Rust.Grammar.Items
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Grammar

private def expectedSupertrait (eof : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eof, eof⟩ TokenTree.span, none, "expected " ++ what⟩

/-- The bounds delegate stops before a written `where` or the body group. -/
@[expose] public def supertraitEnd : TokenTree → Bool
  | .leaf _ (.word "where") | .group .brace .. => true
  | _ => false

/-- One selected trait item with a mandatory supertrait colon; no retry as a
legacy trait. Name, bounds, where clause and associated members use existing
parsers, with the original sibling context and brace-child EOF. -/
public def parseSupertraitPrefix (eof : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated SupertraitItem × List TokenTree) := do
  let (dec, input) ← parseItemDecorationPrefix eof trees
  let .leaf keyword (.word "trait") :: tail := input | throw (expectedSupertrait eof input "trait")
  let (name, tail) ← parseIdentPrefix eof tail
  let (params, tail) ← parseGenericParamsPrefix eof tail
  let (bounds, tail) ← parseTypeBoundsPrefix eof supertraitEnd tail
  let (whereClause, tail) ← parseWhereClausePrefix eof tail
  let (body, rest) ← parseOrderedAssociatedBodyPrefix .traitDecl eof tail
  return (⟨dec, ⟨keyword, name, params, bounds, whereClause, body⟩⟩, rest)

/-- Parse an entire grouped slice, rejecting every trailing sibling. -/
public def parseSupertraitTrees (eof : Nat) (trees : List TokenTree) : Except Diagnostic (Decorated SupertraitItem) := do
  let (item, rest) ← parseSupertraitPrefix eof trees
  if !rest.isEmpty then throw (expectedSupertrait eof rest "end of input")
  return item

/-- Whole-source opt-in entry for a single trait with a written colon. -/
public def parseSupertrait (source : String) : Except Diagnostic (Decorated SupertraitItem) := do
  let grouped ← group (← lex source)
  parseSupertraitTrees grouped.eofByte grouped.trees

/-- Forward composition at exact boundaries: the unraw keyword and untouched
suffix are indices, with shared generic/type delegates and the independent
ordered trait-body relation. -/
public inductive SupertraitPrefix (eof : Nat) : List TokenTree → Decorated SupertraitItem → List TokenTree → Prop where
  | item {trees tail afterName afterParams afterBounds afterWhere rest : List TokenTree}
      {dec : ItemDecoration} {keyword : Span} {name : Ident} {params : Option GenericParams}
      {bounds : BoundsClause GenericBound} {whereClause : Option WhereClause} {body : OrderedAssociatedBody}
      (decoration : parseItemDecorationPrefix eof trees = .ok (dec, .leaf keyword (.word "trait") :: tail))
      (ident : parseIdentPrefix eof tail = .ok (name, afterName))
      (generics : parseGenericParamsPrefix eof afterName = .ok (params, afterParams))
      (supertraits : parseTypeBoundsPrefix eof supertraitEnd afterParams = .ok (bounds, afterBounds))
      (clause : parseWhereClausePrefix eof afterBounds = .ok (whereClause, afterWhere))
      (members : CheckedOrderedAssociatedBody .traitDecl afterWhere body rest) :
      SupertraitPrefix eof trees ⟨dec, ⟨keyword, name, params, bounds, whereClause, body⟩⟩ rest

end Silmaril.Languages.Rust.Grammar
