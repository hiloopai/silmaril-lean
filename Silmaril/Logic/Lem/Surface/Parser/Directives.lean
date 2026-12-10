module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-! Target restrictions and the alternatives of `declare`. -/

private def target : P Target := do
  let t ← current
  let .name s := t.kind | expected "a Lem target"
  next
  match s with
  | "hol" => return .hol
  | "ocaml" => return .ocaml
  | "coq" => return .coq
  | "isabelle" => return .isabelle
  | "tex" => return .tex
  | "html" => return .html
  | "lem" => return .lem
  | _ => throw ⟨t.span, s!"unknown Lem target {repr s}"⟩

def targets : P Targets := do
  if ← accept "non_exec" then return .nonExec
  if ← accept "{" then
    if ← accept "}" then return .only []
    let ts ← sepBy1 ";" target
    expect "}"
    return .only ts
  if ← accept "~{" then
    let ts ← sepBy1 ";" target
    expect "}"
    return .except ts
  return .all

private def component : P Component := do
  if ← accept "function" then return .function
  if ← accept "field" then return .field
  if ← accept "type" then return .ty
  if ← accept "module" then return .mod
  expected "function, field, type or module"

private def precedence : P Nat := do
  let t ← current
  let n ← decimal
  if n > maxOCamlInt then
    throw ⟨t.span, "fixity precedence exceeds the OCaml int range"⟩
  return n

private def fixity : P Fixity := do
  if ← accept "left_assoc" then return .left (← precedence)
  if ← accept "right_assoc" then return .right (← precedence)
  if ← accept "non_assoc" then return .nonAssoc (← precedence)
  return .default

private def termRep : P TermRep := do
  if ← accept "infix" then return .operator (← fixity) (← backend)
  if ← accept "special" then return .special (← stringVal) (← fieldArgs)
  if ← exprStart then return .replacement (← expr)
  return .undefined

private def singleTarget : P Directive := do
  let t ← target
  if ← accept "target_sorts" then
    let id ← path
    expect "="
    let sorts ← many (do return (← peek) matches .sym "_" | .backend _) do
      if ← accept "_" then return none
      return some (← backend)
    return .sorts t id sorts
  expect "target_rep"
  if ← accept "type" then
    let id ← path
    let ps ← params
    expect "="
    return .typeRep t id ps (← ty)
  let isFn ← eitherSym "function" "field"
  let id ← path
  let xs ← many (do return (← peek) matches .name _) name
  expect "="
  return .termRep t (if isFn then .function else .field) id xs (← termRep)

def directive : P Directive := do
  if ← accept "set_flag" then
    let x ← name
    expect "="
    return .flag x (← name)
  if (← peek) matches .name _ then return ← singleTarget
  let ts ← targets
  if ← accept "rename" then
    let kind ← component
    if kind == .mod && (← atSym "=") then
      next
      return .renameModule ts (← name)
    let id ← path
    expect "="
    return .rename ts kind id (← name)
  if ← accept "ascii_rep" then
    let kind ← component
    let id ← path
    expect "="
    return .asciiRep ts kind id (← backend)
  if ← accept "compile_message" then
    let id ← path
    expect "="
    return .compileMessage ts id (← stringVal)
  if ← accept "termination_argument" then
    let id ← path
    expect "="
    return .termination ts id (← eitherSym "automatic" "manual")
  if ← accept "pattern_match" then
    let exhaustive ← eitherSym "exhaustive" "inexhaustive"
    let id ← path
    let ps ← params
    expect "="
    expect "["
    let ctors ← semiList "]" path true
    expect "]"
    let elim ← if ← nameStart then pure (some (← path)) else pure none
    return .patternMatch ts exhaustive id ps ctors elim
  expected "a Lem declaration directive"

end Silmaril.Logic.Lem.Surface.Parser
