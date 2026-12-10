module

public import Silmaril.Logic.Lem.Surface.Lexer.Defs

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-! Token cursor, delimiters and names shared by the Lem productions. -/

structure Cursor where
  tokens : Array Token
  index : Nat := 0

abbrev P := StateT Cursor (Except Diagnostic)

variable {α : Type}

def current (ahead : Nat := 0) : P Token := do
  let s ← get
  return s.tokens[s.index + ahead]?.getD ⟨.eof, default, .adjacent⟩

def peek : P Kind := do return (← current).kind

def atSym (s : String) : P Bool := do return (← peek) == .sym s

def next : P Unit := modify fun s => {s with index := s.index + 1}

def accept (s : String) : P Bool := do
  if ← atSym s then
    next
    return true
  return false

private def describe : Kind → String
  | .sym s | .name s => reprStr s
  | .tyvar s => "'" ++ s
  | .nvar s => "''" ++ s
  | .backend _ => "a backend name"
  | .literal _ => "a literal"
  | .eof => "end of file"

def expected (what : String) : P α := do
  let t ← current
  throw ⟨t.span, s!"expected {what}, found {describe t.kind}"⟩

def expect (s : String) : P Unit := do
  unless ← accept s do expected (reprStr s)

def eitherSym (yes no : String) : P Bool := do
  if ← accept yes then return true
  if ← accept no then return false
  expected s!"{repr yes} or {repr no}"

def finish (start : Position) (value : α) : P (Located α) := do
  let s ← get
  let stop := (s.tokens[s.index - 1]?.map (·.span.stop)).getD start
  return ⟨⟨start,stop⟩, value⟩

def located (p : P α) : P (Located α) := do
  let start := (← current).span.start
  finish start (← p)

def remaining : P Nat := do
  let s ← get
  return s.tokens.size - s.index

def exhausted : P α := do
  throw ⟨(← current).span, "parser input budget exhausted"⟩

private def manyLoop (test : P Bool) (item : P α) (acc : List α) : Nat → P (List α)
  | 0 => exhausted
  | n+1 => do
    if ← test then
      let v ← item
      manyLoop test item (v :: acc) n
    else return acc.reverse

/-- Each successful iteration consumes at least one token. EOF is never consumed. -/
def many (test : P Bool) (item : P α) : P (List α) := do
  manyLoop test item [] (← remaining)

def someItems (test : P Bool) (item : P α) : P (List α) := do
  let first ← item
  return first :: (← many test item)

def sepBy1 (sep : String) (item : P α) : P (List α) :=
  someItems (accept sep) item

/-- Remainder of a semicolon-separated list after its first element. -/
def semiTail (stop : String) (item : P α) : P (List α) :=
  many (do return (← accept ";") && !(← atSym stop)) item

def semiList (stop : String) (item : P α) (emptyOK : Bool) : P (List α) := do
  if emptyOK && (← atSym stop) then return []
  let first ← item
  return first :: (← semiTail stop item)

def chainRight (item : P (Located α)) (op : String)
    (make : Located α → Located α → α) : P (Located α) := do
  let head ← item
  let tail ← many (accept op) item
  let last :: rev := (head :: tail).reverse | return head
  return rev.foldl (fun r l => ⟨⟨l.span.start, r.span.stop⟩, make l r⟩) last

def decimal : P Nat := do
  if let .literal (.num s n) ← peek then
    if s.toList.all Char.isDigit then
      next
      return n
  expected "a decimal natural number"

def backend : P String := do
  let .backend s ← peek | expected "a backtick-delimited name"
  next
  return s

/-- Directives and name restrictions use the spliced but still escaped text. -/
def stringVal : P String := do
  let .literal (.str s _) ← peek | expected "a string literal"
  next
  return s

def nameStart : P Bool := do
  match ← peek with
  | .name _ => return true
  | .sym "(" =>
    let .sym op := (← current 1).kind | return false
    return (infixInfo op).isSome
  | _ => return false

def name : P Name := located do
  if let .name x ← peek then
    next
    return x
  unless ← nameStart do expected "an identifier or parenthesized infix name"
  expect "("
  let t ← current
  let .sym op := t.kind | expected "an infix name"
  next
  let gap := (← current).gap
  expect ")"
  unless (t.gap == .adjacent && gap == .adjacent) ||
      (t.gap == .space && gap == .space && (op.startsWith "*" || op.endsWith "*")) do
    throw ⟨t.span, "illegal whitespace in parenthesized infix name"⟩
  return op

def path : P Path := do
  let head ← name
  return ⟨head, ← many (accept ".") name⟩

def param : P Param := do
  let t ← current
  match t.kind with
  | .tyvar x => next; return .ty ⟨t.span,x⟩
  | .nvar x => next; return .length ⟨t.span,x⟩
  | _ => expected "a type or length variable"

def params : P (List Param) :=
  many (do return (← peek) matches .tyvar _ | .nvar _) param

end Silmaril.Logic.Lem.Surface.Parser
