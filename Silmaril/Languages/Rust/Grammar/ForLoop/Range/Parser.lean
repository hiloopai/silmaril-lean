module

public import Silmaril.Languages.Rust.Grammar.ForLoop.Range.Defs
import all Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Languages.Rust.Grammar

private structure RangeForBody where
  openBrace : Span
  closeBrace : Span
  children : List TokenTree
  suffix : List TokenTree

private def RangeForBody.trees (body : RangeForBody) : List TokenTree :=
  .group .brace body.openBrace body.closeBrace body.children :: body.suffix

private def splitRangeForBody : List TokenTree → Option (List TokenTree × RangeForBody)
  | .group .brace opening closing children :: suffix =>
    some ([], ⟨opening, closing, children, suffix⟩)
  | tree :: rest => (splitRangeForBody rest).map fun (header, body) => (tree :: header, body)
  | [] => none

private def expectedRangeFor (eofByte : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "expected " ++ what⟩

private def isDecimalBound : Option Expr → Bool
  | none | some (.natLit ..) => true
  | _ => false

private def rangeForIterator (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (RangeExpr × RangeForBody) := do
  let some (iteratorInput, body) := splitRangeForBody trees
    | throw (expectedRangeFor eofByte [] "brace group after for iterator")
  let (selected, rest) ← Parser.expressionPrefix .ranges fuel body.openBrace.startByte iteratorInput
  unless rest.isEmpty do
    throw (expectedRangeFor body.openBrace.startByte rest "end of range for iterator")
  let .range iterator := selected
    | throw (expectedRangeFor body.openBrace.startByte iteratorInput "decimal range for iterator")
  unless isDecimalBound iterator.start && isDecimalBound iterator.stop do
    throw ⟨.parse, .unsupported, iterator.span, none, "range for bounds must be bare decimals"⟩
  return (iterator, body)

private def rangeForHeader (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (RangeForHeader × RangeForBody) := do
  let (label, cursor) ← Parser.loopLabel ⟨trees, eofByte⟩
  let .leaf keyword (.word "for") :: rest := cursor.trees
    | throw (expectedRangeFor cursor.eofByte cursor.trees "for")
  let ((pattern, inSpan), rest) ← Parser.forPatternHeadPrefix fuel cursor.eofByte rest
  let (iterator, body) ← rangeForIterator fuel cursor.eofByte rest
  return (⟨keyword, pattern, inSpan, iterator, label⟩, body)

/-- Opt in to a decimal range iterator in an optionally labeled `for` header.
The isolated header uses the body opening byte as its EOF. This leaves
the brace group and subsequent siblings available to the caller. -/
public def parseRangeForHeaderPrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (RangeForHeader × List TokenTree) := do
  let (header, body) ← rangeForHeader fuel eofByte trees
  return (header, body.trees)

/-- Opt in to a decimal range `for` with an ordinary legacy block.
The same caller budget is available to the pattern, iterator, and block.
The first brace is found by a structural scan of outer siblings. -/
public def parseRangeForPrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (RangeForLoop × List TokenTree) := do
  let (header, body) ← rangeForHeader fuel eofByte trees
  let (block, rest) ← Parser.blockPrefixWithFuel fuel eofByte body.trees
  return (⟨header, body.openBrace, body.closeBrace, block⟩, rest)

end Silmaril.Languages.Rust.Grammar
