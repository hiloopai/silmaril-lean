module

public import Silmaril.Logic.Lem.Surface.Parser.Basic

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-! Length terms, types, schemes and groups of type definitions. -/

private def lengthAtom (nested : P Length) : P Length := located do
  match ← peek with
  | .nvar x => next; return .var x
  | .literal (.num ..) => return .const (← decimal)
  | .sym "(" =>
    next
    let n ← nested
    expect ")"
    return .paren n
  | _ => expected "a length variable, decimal number or parenthesized length"

private def lengthP : Nat → P Length
  | 0 => exhausted
  | n+1 => fun s =>
    let product := chainRight (lengthAtom (lengthP n)) "*" LengthNode.times
    chainRight product "+" LengthNode.plus s

def length : P Length := do lengthP (← remaining)

/-- Lengths and types have disjoint initial tokens after opening parentheses. -/
private def startsLength (tokens : Array Token) (i : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    match tokens[i]?.map Token.kind with
    | some (.sym "(") => startsLength tokens (i+1) n
    | some (.nvar _) | some (.literal (.num ..)) => true
    | _ => false

private def isLength : P Bool := do
  let s ← get
  return startsLength s.tokens s.index (s.tokens.size - s.index)

private def typeAtom (nested : P Ty) : P Ty := located do
  if ← nameStart then return .app (← path) []
  match ← peek with
  | .sym "_" => next; return .wild
  | .tyvar x => next; return .var x
  | .backend x => next; return .backend x []
  | .sym "(" =>
    next
    let t ← nested
    expect ")"
    return .paren t
  | _ => expected "a type"

private def typeArgStart : P Bool := do
  return (← peek) matches .sym "(" | .sym "_" | .tyvar _ | .nvar _ | .backend _
    | .name _ | .literal (.num ..)

private def typeArg (nested : P Ty) : P Ty := do
  if ← isLength then
    let n ← lengthAtom length
    return ⟨n.span, .length n⟩
  typeAtom nested

private def typeApp (nested : P Ty) : P Ty := do
  let head ← typeAtom nested
  match head.val with
  | .app id _ => finish head.span.start (.app id (← many typeArgStart (typeArg nested)))
  | .backend id _ => finish head.span.start (.backend id (← many typeArgStart (typeArg nested)))
  | _ => return head

private def typeProduct (nested : P Ty) : P Ty := do
  let first ← typeApp nested
  if !(← atSym "*") then return first
  let rest ← many (accept "*") (typeApp nested)
  finish first.span.start (.tuple (first :: rest))

/-- Type parser with explicit fuel for nested parentheses. `ty` uses the remaining input size. -/
def typeP : Nat → P Ty
  | 0 => exhausted
  | n+1 => fun s => chainRight (typeProduct (typeP n)) "->" TypeNode.arrow s

def ty : P Ty := do typeP (← remaining)

def annotation : P (Option Ty) := do
  if ← accept ":" then return some (← ty)
  return none

private def rangeConstraint : P RangeConstraint := do
  let l ← length
  let fixed ← eitherSym "=" ">="
  let r ← length
  return if fixed then .fixed l r else .bounded l r

private def classConstraint (inst : Bool) : P (Path × Param) := do
  let cls ← path
  if inst && !((← peek) matches .tyvar _) then
    expected "a type variable in an instance constraint"
  return (cls, ← param)

/-- Distinguish a class constraint from a type application without reparsing the type. -/
private def classStart : P Bool := do
  unless ← nameStart do return false
  let saved ← get
  let _ ← path
  let var := (← peek) matches .tyvar _ | .nvar _
  let sep := (← current 1).kind
  set saved
  return var && (sep matches .sym "," | .sym ";" | .sym "=>")

def quantification (inst : Bool) : P (Option Quantification) := do
  unless ← accept "forall" do return none
  let ps ← params
  expect "."
  let classes ← if ← classStart then sepBy1 "," (classConstraint inst) else pure []
  let hasRanges ← if inst then pure false else if classes.isEmpty then isLength else accept ";"
  let ranges ← if hasRanges then sepBy1 "," rangeConstraint else pure []
  unless classes.isEmpty && ranges.isEmpty do expect "=>"
  return some ⟨ps, classes, ranges⟩

def scheme : P Scheme := do return ⟨← quantification false, ← ty⟩

def instanceArg : P Ty := do
  if ← isLength then
    let n ← length
    return ⟨n.span, .length n⟩
  ty

def namedType : P (Name × Ty) := do
  let x ← name
  expect ":"
  return (x, ← ty)

private def ctor : P (Name × List Ty) := do
  let x ← name
  let args ← if ← accept "of" then sepBy1 "*" (typeApp ty) else pure []
  return (x,args)

private def typeBody : P TypeBody := do
  unless ← accept "=" do return .opaque
  if ← accept "<|" then
    let fs ← semiList "|>" namedType false
    expect "|>"
    return .record fs
  if ← accept "|" then return .variant (← sepBy1 "|" ctor)
  if ← nameStart then
    let saved ← get
    let _ ← name
    let variant := (← peek) matches .sym "of" | .sym "|"
    set saved
    if variant then return .variant (← sepBy1 "|" ctor)
  return .abbrev (← ty)

def typeDef : P TypeDef := do
  let x ← name
  let ps ← params
  let mut sectionName := none
  if ← accept "[" then
    let key ← name
    expect "="
    sectionName := some (key, ← stringVal)
    expect "]"
  return ⟨x, ps, sectionName, ← typeBody⟩

end Silmaril.Logic.Lem.Surface.Parser
