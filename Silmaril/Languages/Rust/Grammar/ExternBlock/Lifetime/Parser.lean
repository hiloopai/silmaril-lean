module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Defs
import Silmaril.Languages.Rust.Grammar.ItemSequence

/-! # Foreign function lifetime clause parser -/

namespace Silmaril.Languages.Rust.Grammar

private def lifetimeExpected (eofByte : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "expected " ++ what⟩

private def parseForeignLifetime (binder : Bool) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignLifetime × List TokenTree) := do
  let .leaf apostrophe (.punct '\'' .joint) :: .leaf name (.word spelling) :: rest := trees
    | throw (lifetimeExpected eofByte trees "lifetime")
  unless foreignLifetimeName binder spelling do
    throw (lifetimeExpected eofByte trees (if binder then "lifetime parameter name" else "lifetime name"))
  return (⟨apostrophe, name, spelling⟩, rest)

private def takeLifetimePunct (ch : Char) : List TokenTree → Option (Span × List TokenTree)
  | .leaf span (.punct actual _) :: rest => if actual == ch then some (span, rest) else none
  | _ => none

private def parseForeignLifetimeList {α : Type} (eofByte : Nat) (stops : List Char)
    (separator : Char) (expectedEnd : String) (parse : List TokenTree → Except Diagnostic (α × List TokenTree)) :
    Nat → List TokenTree → Except Diagnostic (List (ForeignLifetimeEntry α) × List TokenTree)
  | 0, trees =>
    .error { lifetimeExpected eofByte trees expectedEnd with
      code := .unsupported, message := "foreign lifetime list budget exhausted" }
  | fuel + 1, trees => do
    if foreignLifetimeStops stops trees then return ([], trees)
    let (entry, rest) ← parse trees
    if let some (span, afterSeparator) := takeLifetimePunct separator rest then
      let (entries, suffix) ← parseForeignLifetimeList eofByte stops separator expectedEnd parse fuel afterSeparator
      return (⟨entry, some span⟩ :: entries, suffix)
    if foreignLifetimeStops stops rest then return ([⟨entry, none⟩], rest)
    throw (lifetimeExpected eofByte rest expectedEnd)

private def parseForeignLifetimeBounds (eofByte : Nat) (stops : List Char) (trees : List TokenTree) :
    Except Diagnostic (ForeignLifetimeBounds × List TokenTree) := do
  let .leaf colon (.punct ':' _) :: rest := trees | throw (lifetimeExpected eofByte trees ":")
  let (bounds, suffix) ← parseForeignLifetimeList eofByte stops '+' "+ or end of lifetime bounds"
    (parseForeignLifetime false eofByte) (rest.length + 1) rest
  return (⟨colon, bounds⟩, suffix)

private def parseForeignLifetimeParam (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignLifetimeParam × List TokenTree) := do
  let (attrs, input) ← ItemSequence.parseOuterAttrs eofByte trees
  let (name, rest) ← parseForeignLifetime true eofByte input
  if foreignLifetimeStops [':'] rest then
    let (bounds, suffix) ← parseForeignLifetimeBounds eofByte [',', '>'] rest
    return (⟨attrs, name, some bounds⟩, suffix)
  return (⟨attrs, name, none⟩, rest)

/-- Parse an optional lifetime-only angle clause at the foreign name suffix. -/
public def parseForeignLifetimeParamsPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option ForeignLifetimeParams × List TokenTree) := do
  let .leaf openAngle (.punct '<' _) :: rest := trees | return (none, trees)
  let (params, suffix) ← parseForeignLifetimeList eofByte ['>'] ',' ", or >"
    (parseForeignLifetimeParam eofByte) (rest.length + 1) rest
  let .leaf closeAngle (.punct '>' _) :: suffix := suffix | throw (lifetimeExpected eofByte suffix ">")
  return (some ⟨openAngle, params, closeAngle⟩, suffix)

private def parseForeignLifetimePredicate (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignLifetimePredicate × List TokenTree) := do
  let (name, rest) ← parseForeignLifetime false eofByte trees
  let (bounds, suffix) ← parseForeignLifetimeBounds eofByte [',', ';'] rest
  return (⟨name, bounds⟩, suffix)

/-- Parse an optional lifetime-only `where` clause, leaving the semicolon. -/
public def parseForeignLifetimeWherePrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option ForeignLifetimeWhere × List TokenTree) := do
  let .leaf whereSpan (.word "where") :: rest := trees | return (none, trees)
  let (predicates, suffix) ← parseForeignLifetimeList eofByte [';'] ',' ", or ;"
    (parseForeignLifetimePredicate eofByte) (rest.length + 1) rest
  return (some ⟨whereSpan, predicates⟩, suffix)

end Silmaril.Languages.Rust.Grammar
