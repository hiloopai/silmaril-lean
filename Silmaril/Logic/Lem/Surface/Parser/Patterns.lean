module

public import Silmaril.Logic.Lem.Surface.Parser.Types

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-! Atomic patterns, constructor application, cons, and let heads. -/

def patternStart : P Bool := do
  return (← peek) matches .name _ | .literal _ | .sym "_" | .sym "("
    | .sym "<|" | .sym "[" | .sym "[|"

def assignment {α : Type} (rhs : P α) : P (Path × α) := do
  let id ← path
  expect "="
  return (id, ← rhs)

private def patternAtom (nested atom : P Pattern) : P Pattern := located do
  if ← nameStart then
    let id ← path
    if id.rest.isEmpty && (← atSym "+") then
      next
      return .add id.root (← decimal)
    return .app id []
  match ← peek with
  | .sym "_" => next; return .wild
  | .literal l => next; return .lit l
  | .sym "(" =>
    next
    if ← accept ")" then return .lit .unit
    let p ← nested
    let node ← match ← peek with
      | .sym "as" => next; pure (PatternNode.alias p (← name))
      | .sym ":" => next; pure (.typed p (← ty))
      | .sym "," => next; pure (.tuple (p :: (← sepBy1 "," nested)))
      | _ => pure (.paren p)
    expect ")"
    return node
  | .sym "<|" =>
    next
    let fields ← semiList "|>" (assignment nested) false
    expect "|>"
    return .record fields
  | .sym "[" =>
    next
    let ps ← semiList "]" nested true
    expect "]"
    return .list ps
  | .sym "[|" =>
    next
    let first ← atom
    let node ←
      if ← patternStart then pure (PatternNode.vectorConcat (first :: (← many patternStart atom)))
      else pure (.vector (first :: (← semiTail "|]" atom)))
    expect "|]"
    return node
  | _ => expected "a pattern"

private def patternApp (atom : P Pattern) : P Pattern := do
  let head ← atom
  if let .app id [] := head.val then
    return ← finish head.span.start (.app id (← many patternStart atom))
  return head

/-- Pattern parser with explicit nesting fuel. The flag selects atomic patterns. -/
def patternP : Nat → Bool → P Pattern
  | 0, _ => exhausted
  | n+1, atomic => fun s =>
    let atom := patternAtom (patternP n false) (patternP n true)
    if atomic then atom s else chainRight (patternApp atom) "::" PatternNode.cons s

def pat : P Pattern := do patternP (← remaining) false

def atomicPats : P (List Pattern) := do
  someItems patternStart (patternP (← remaining) true)

/-- A bare, unqualified application defines a function. Parentheses force a value
pattern. Recursive clauses require a name and at least one atomic parameter. -/
def binding (recursive : Bool) (rhs : P Expr) : P (Binding Expr) := do
  let head ←
    if recursive then do
      let f ← name
      pure (BindingHead.function f (← atomicPats))
    else do
      let p ← pat
      match p.val with
      | .app ⟨f,[]⟩ (arg :: args) => pure (.function f (arg :: args))
      | _ => pure (.value p)
  let ann ← annotation
  expect "="
  return ⟨head, ann, ← rhs⟩

end Silmaril.Logic.Lem.Surface.Parser
