module

public import Silmaril.Languages.Rust.Syntax.Generics
import Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.SimplePath

/-!
# Rust 2024 generic declarations and bounds

These productions use the grouped token contract, including source order,
spelling, punctuation spacing, and half-open UTF-8 byte ranges. Pass the actual
source EOF byte, or the closing delimiter's start byte for a group interior.

The scope and rustc 1.85.0 probes are in `docs/projects/compilers/rust-generics.md`.
Types and trait paths use the existing grammar. The optional declaration and
where-clause entry points commit when they see the exact introducer.
-/

namespace Silmaril.Languages.Rust.Grammar

private abbrev Parsed (α : Type) := α × List TokenTree

private def expected (eofByte : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "expected " ++ what⟩

private def isPunct (ch : Char) : TokenTree → Bool
  | .leaf _ (.punct found _) => found == ch
  | _ => false

private def takePunct (ch : Char) : List TokenTree → Option (Span × List TokenTree)
  | token :: rest => if isPunct ch token then some (token.span, rest) else none
  | _ => none

private def requireColon (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Parsed Span) := do
  if (splitSimplePathSeparator trees).isSome then throw (expected eofByte trees ":")
  let some colon := takePunct ':' trees | throw (expected eofByte trees ":")
  return colon

private def isEnd (terminal : TokenTree → Bool) (trees : List TokenTree) : Bool :=
  trees.head?.elim true terminal

private def parseList {α : Type} (eofByte : Nat) (terminal : TokenTree → Bool) (separator : Char)
    (expectedEnd : String) (parse : List TokenTree → Except Diagnostic (Parsed α)) :
    Nat → List TokenTree → Except Diagnostic (Parsed (List (GenericListEntry α)))
  | 0, trees =>
    .error { expected eofByte trees expectedEnd with
      code := .unsupported, message := "generics parser recursion budget exhausted" }
  | fuel + 1, trees => do
    if isEnd terminal trees then return ([], trees)
    let (value, rest) ← parse trees
    if let some (separatorSpan, after) := takePunct separator rest then
      let (entries, suffix) ← parseList eofByte terminal separator expectedEnd parse fuel after
      return (⟨value, some separatorSpan⟩ :: entries, suffix)
    if isEnd terminal rest then return ([⟨value, none⟩], rest)
    throw (expected eofByte rest expectedEnd)

private def listEnd {α : Type} (spanOf : α → Span) (fallback : Nat)
    (entries : List (GenericListEntry α)) : Nat :=
  entries.getLast?.elim fallback (fun entry => (entry.separator.getD (spanOf entry.value)).endByte)

private def parseLifetime (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Parsed Lifetime) := do
  -- The lexer has already checked the spelling of the lifetime token. Bare
  -- keywords other than `static` are excluded here. The placeholder is allowed.
  let .leaf apostrophe (.punct '\'' .joint) :: .leaf name (.word spelling) :: rest := trees
    | throw (expected eofByte trees "lifetime")
  if spelling != "static" && isRust2024Reserved spelling then
    throw (expected eofByte (.leaf name (.word spelling) :: rest) "lifetime name")
  return (⟨⟨apostrophe.startByte, name.endByte⟩, spelling⟩, rest)

-- The shared parser's node range ends at its last consumed sibling. Successive
-- source siblings have positive width and disjoint ranges at this boundary.
private def spell {α : Type} (value : α) (span : Span) (trees : List TokenTree) : GenericSpelling α :=
  ⟨value, trees.takeWhile (fun tree => tree.span.endByte ≤ span.endByte)⟩

private def parseType (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Parsed (GenericSpelling Ty)) := do
  let (ty, rest) ← parseTyPrefix eofByte trees
  return (spell ty ty.span trees, rest)

private def parseTraitPath (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Parsed (Option Span × GenericSpelling (SourcePath Ty))) := do
  let (question, pathStart) := match takePunct '?' trees with
    | some (span, rest) => (some span, rest)
    | none => (none, trees)
  let (path, rest) ← parsePathPrefix .ty eofByte pathStart
  return ((question, spell path path.span pathStart), rest)

private def parseBound (eofByte : Nat) (trees : List TokenTree) : Except Diagnostic (Parsed GenericBound) := do
  match trees with
  | .leaf _ (.punct '\'' _) :: _ =>
    (parseLifetime eofByte trees).map fun (name, rest) => (.lifetime name, rest)
  | .group .paren openParen closeParen children :: rest =>
    let ((question, path), inside) ← parseTraitPath closeParen.startByte children
    unless inside.isEmpty do throw (expected closeParen.startByte inside "end of trait bound")
    return (.trait ⟨⟨openParen.startByte, closeParen.endByte⟩, some (openParen, closeParen),
      question, path⟩, rest)
  | _ =>
    let ((question, path), rest) ← parseTraitPath eofByte trees
    let span : Span := ⟨question.elim path.ast.span.startByte Span.startByte,
      path.ast.span.endByte⟩
    return (.trait ⟨span, none, question, path⟩, rest)

-- Each iteration that recurs consumes at least one physical separator byte in
-- these productions. The original EOF byte plus one also allows the final stop.
private def parseBounds {α : Type} (eofByte : Nat) (terminal : TokenTree → Bool) (spanOf : α → Span)
    (parse : Nat → List TokenTree → Except Diagnostic (Parsed α)) (trees : List TokenTree) :
    Except Diagnostic (Parsed (BoundsClause α)) := do
  let (colon, rest) ← requireColon eofByte trees
  let (entries, suffix) ← parseList eofByte terminal '+' "+ or end of bounds"
    (parse eofByte) (eofByte + 1) rest
  return (⟨⟨colon.startByte, listEnd spanOf colon.endByte entries⟩, colon, entries⟩, suffix)

/-- Parse a required `:` and the following lifetime bounds. A bound list may be
empty or have a trailing `+` before EOF or a caller-supplied terminal sibling.
The terminal is left in the original suffix. -/
public def parseLifetimeBoundsPrefix (eofByte : Nat) (terminal : TokenTree → Bool)
    (trees : List TokenTree) : Except Diagnostic (BoundsClause Lifetime × List TokenTree) :=
  parseBounds eofByte terminal Lifetime.span parseLifetime trees

/-- Parse a required `:` and the following trait or lifetime bounds, with the
same terminal contract as `parseLifetimeBoundsPrefix`. -/
public def parseTypeBoundsPrefix (eofByte : Nat) (terminal : TokenTree → Bool)
    (trees : List TokenTree) : Except Diagnostic (BoundsClause GenericBound × List TokenTree) :=
  parseBounds eofByte terminal GenericBound.span parseBound trees

private def paramEnd (tree : TokenTree) : Bool := isPunct ',' tree || isPunct '>' tree

private def parseParam (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Parsed GenericParam) := do
  match trees with
  | .leaf _ (.punct '\'' _) :: _ =>
    let (name, rest) ← parseLifetime eofByte trees
    if (takePunct ':' rest).isNone then return (.lifetime name.span name none, rest)
    let (bounds, suffix) ← parseLifetimeBoundsPrefix eofByte paramEnd rest
    return (.lifetime ⟨name.span.startByte, bounds.span.endByte⟩ name (some bounds), suffix)
  | .leaf constSpan (.word "const") :: rest =>
    let (name, rest) ← parseIdentPrefix eofByte rest
    let (colon, rest) ← requireColon eofByte rest
    let (ty, suffix) ← parseType eofByte rest
    return (.const ⟨constSpan.startByte, ty.ast.span.endByte⟩ constSpan name colon ty, suffix)
  | _ =>
    let (name, rest) ← parseIdentPrefix eofByte trees
    if (takePunct ':' rest).isNone then return (.type name.span name none, rest)
    let (bounds, suffix) ← parseTypeBoundsPrefix eofByte paramEnd rest
    return (.type ⟨name.span.startByte, bounds.span.endByte⟩ name (some bounds), suffix)

/-- Parse optional generic parameters after an item name. An absent opening
`<` returns `none` with the original input. A written clause consumes exactly
through its closing `>`, even when followed by adjacent punctuation. -/
public def parseGenericParamsPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option GenericParams × List TokenTree) := do
  let some (openAngle, rest) := takePunct '<' trees | return (none, trees)
  let (params, rest) ← parseList eofByte (isPunct '>') ',' ", or >"
    (parseParam eofByte) (eofByte + 1) rest
  let some (closeAngle, suffix) := takePunct '>' rest | throw (expected eofByte rest ">")
  return (some ⟨⟨openAngle.startByte, closeAngle.endByte⟩, openAngle, params, closeAngle⟩, suffix)

private def whereEnd : TokenTree → Bool
  | .group .brace .. | .leaf _ (.punct ';' _) => true
  | _ => false

private def predicateEnd (tree : TokenTree) : Bool := isPunct ',' tree || whereEnd tree

private def parsePredicate (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Parsed WherePredicate) := do
  if let .leaf _ (.punct '\'' _) :: _ := trees then
    let (name, rest) ← parseLifetime eofByte trees
    let (bounds, suffix) ← parseLifetimeBoundsPrefix eofByte predicateEnd rest
    return (.lifetime ⟨name.span.startByte, bounds.span.endByte⟩ name bounds, suffix)
  let (ty, rest) ← parseType eofByte trees
  let (bounds, suffix) ← parseTypeBoundsPrefix eofByte predicateEnd rest
  return (.type ⟨ty.ast.span.startByte, bounds.span.endByte⟩ ty bounds, suffix)

/-- Parse an optional `where` clause before a brace group, a semicolon, or EOF.
Omission keeps all siblings. A written clause keeps the body or semicolon in
the original suffix, including when its predicate list is empty. -/
public def parseWhereClausePrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option WhereClause × List TokenTree) := do
  let .leaf whereSpan (.word "where") :: rest := trees | return (none, trees)
  -- Immediately after `where` rustc chooses the reserved generic-list spelling
  -- for `<Name>`. After a comma or inside parentheses it can be a projection.
  if let .leaf start (.punct '<' _) :: .leaf _ (.word _) :: .leaf stop (.punct '>' _) :: _ := rest then
    throw ⟨.parse, .unsupported, ⟨start.startByte, stop.endByte⟩, none,
      "generic parameters immediately after where are reserved"⟩
  let (predicates, suffix) ← parseList eofByte whereEnd ',' ", or end of where clause"
    (parsePredicate eofByte) (eofByte + 1) rest
  return (some ⟨⟨whereSpan.startByte, listEnd WherePredicate.span whereSpan.endByte predicates⟩,
    whereSpan, predicates⟩, suffix)

end Silmaril.Languages.Rust.Grammar
