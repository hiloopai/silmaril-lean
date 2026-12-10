module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-!
Expression parsing follows the binding powers of the reference grammar. Right-extending
forms (such as `if`) consume an entire expression. They may follow most infix operators,
but are excluded by the reference productions for `>=`, `>=…` and record update bases.
-/

private abbrev ReadExpr := Nat → Bool → P Expr

def fieldStart : P Bool := do
  return (← peek) matches .name _ | .literal _ | .nvar _ | .backend _ | .sym "(" | .sym "["
    | .sym "[|" | .sym "{" | .sym "<|" | .sym "begin" | .sym "match" | .sym "function" | .sym "do"

private def rightStart : P Bool := do
  return (← peek) matches .sym "forall" | .sym "exists" | .sym "if" | .sym "fun" | .sym "let"

def exprStart : P Bool := do return (← fieldStart) || (← rightStart)

private def binderTest : P Bool := do return (← nameStart) || (← atSym "(")

private def binderItem (full : P Expr) : P (Binder Expr) := do
  if ← nameStart then return .name (← name)
  expect "("
  let p ← pat
  let setDomain ← eitherSym "IN" "MEM"
  let e ← full
  expect ")"
  return if setDomain then .set p e else .list p e

private def binders (full : P Expr) : P (List (Binder Expr)) :=
  someItems binderTest (binderItem full)

private def rightExpr (full : P Expr) : P Expr := located do
  match ← peek with
  | .sym "if" =>
    next
    let c ← full
    expect "then"
    let t ← full
    expect "else"
    return .ite c t (← full)
  | .sym "let" =>
    next
    let b ← binding false full
    expect "in"
    return .letIn b (← full)
  | .sym "fun" =>
    next
    let ps ← atomicPats
    expect "->"
    return .lambda ps (← full)
  | _ =>
    let universal ← eitherSym "forall" "exists"
    let bs ← binders full
    expect "."
    return .quant universal bs (← full)

private def comprehension (full : P Expr) (isList : Bool) (e : Expr) : P ExprNode := do
  let start := (← current).span.start
  if ← accept "forall" then
    let bs ← binders full
    if !isList && (← atSym ".") then
      next
      let pred ← finish start (ExprNode.quant true bs (← full))
      return .comprehension false e [] pred
    expect "|"
    return .comprehension isList e bs (← full)
  if isList then expected "forall in a list comprehension"
  return .comprehension false e [] (← full)

private def collection (full : P Expr) (isList : Bool) : P ExprNode := do
  let stop := if isList then "]" else "}"
  let make := if isList then ExprNode.list else ExprNode.set
  if ← accept stop then return make []
  let e ← full
  let node ← if ← accept "|" then comprehension full isList e
    else pure (make (e :: (← semiTail stop full)))
  expect stop
  return node

private def recordExpr (readExpr : ReadExpr) : P ExprNode := do
  let full := readExpr 1 true
  let base ← readExpr 5 false
  if ← accept "with" then
    let fields ← semiList "|>" (assignment full) false
    expect "|>"
    return .record (some base) fields
  let .ident id := base.val | expected "with after record update base"
  expect "="
  let rhs ← full
  let fields ← semiTail "|>" (assignment full)
  expect "|>"
  return .record none ((id,rhs) :: fields)

private def armItem (p : P Expr) : P (Pattern × Expr) := do
  let x ← pat
  expect "->"
  return (x,← p)

private def doItem (p : P Expr) : P (Pattern × Expr) := do
  let x ← pat
  expect "<-"
  let e ← p
  expect ";"
  return (x,e)

private def arms (full : P Expr) : P (List (Pattern × Expr)) := do
  let _ ← accept "|"
  let branches ← sepBy1 "|" (armItem full)
  expect "end"
  return branches

private def atomExpr (readExpr : ReadExpr) : P Expr := located do
  let full := readExpr 1 true
  if ← nameStart then return .ident (← path)
  match ← peek with
  | .literal l => next; return .lit l
  | .backend x => next; return .backend x
  | .nvar x => next; return .lengthVar x
  | .sym "(" =>
    next
    if ← accept ")" then return .lit .unit
    let e ← full
    let node ← match ← peek with
      | .sym ":" => next; pure (ExprNode.typed e (← ty))
      | .sym "," => next; pure (.tuple (e :: (← sepBy1 "," full)))
      | _ => pure (.paren e)
    expect ")"
    return node
  | .sym "begin" =>
    next
    let e ← full
    expect "end"
    return .block e
  | .sym "[" => next; collection full true
  | .sym "{" => next; collection full false
  | .sym "[|" =>
    next
    let xs ← semiList "|]" full true
    expect "|]"
    return .vector xs
  | .sym "<|" => next; recordExpr readExpr
  | .sym "match" =>
    next
    let e ← full
    expect "with"
    return .cases (some e) (← arms full)
  | .sym "function" => next; return .cases none (← arms full)
  | .sym "do" =>
    next
    let monad ← path
    let bs ← many patternStart (doItem full)
    expect "in"
    let result ← full
    expect "end"
    return .doBlock monad bs result
  | _ => expected "an expression"

private def fieldExpr (readExpr : ReadExpr) : P Expr := do
  let e ← atomExpr readExpr
  if ← accept "." then return ← finish e.span.start (.field e (← path))
  if ← accept ".[" then
    let first ← length
    let last ← if ← accept "." then do
        expect "."
        pure (some (← length))
      else pure none
    expect "]"
    return ← finish e.span.start (.access e first last)
  return e

private def application (readExpr : ReadExpr) : P Expr := do
  let fn ← fieldExpr readExpr
  let args ← many fieldStart (fieldExpr readExpr)
  return args.foldl (fun f x => ⟨⟨f.span.start, x.span.stop⟩, .app f x⟩) fn

private def infixTail (readExpr : ReadExpr) (prec : Nat) (allowRight : Bool)
    (left : Expr) : Nat → P Expr
  | 0 => exhausted
  | n+1 => do
    let t ← current
    let .sym op := t.kind | return left
    let some (power,rightAssoc) := infixInfo op | return left
    if power < prec then return left
    next
    let right ← readExpr (if rightAssoc then power else power+1)
      (allowRight && !op.startsWith ">=")
    let node := if op == "::" then ExprNode.cons left right
      else .binop left ⟨t.span,op⟩ right
    infixTail readExpr prec allowRight ⟨⟨left.span.start,right.span.stop⟩,node⟩ n

/-- Explicit nesting budget, minimum infix tier and permission for a bare
right-extending form. `expr` uses the remaining input size, tier 1 and `true`. -/
def exprP : Nat → Nat → Bool → P Expr
  | 0, _, _ => exhausted
  | n+1, prec, allowRight => do
    if allowRight && (← rightStart) then return ← rightExpr (exprP n 1 true)
    let left ← application (exprP n)
    infixTail (exprP n) prec allowRight left (← remaining)

def expr : P Expr := do exprP (← remaining) 1 true

/-- Conclusions and special backend replacements take field expressions as arguments. -/
def fieldArgs : P (List Expr) := do
  many fieldStart (fieldExpr (exprP (← remaining)))

end Silmaril.Logic.Lem.Surface.Parser
