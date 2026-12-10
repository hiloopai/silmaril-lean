module

public import Silmaril.Logic.Lem.Surface.Parser.Directives

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-! Files and nested modules are nonempty sequences of declarations. -/

private def specName : P (Name × Option String) := do
  let x ← name
  let ascii ← if ← accept "[" then do
      let s ← backend
      expect "]"
      pure (some s)
    else pure none
  expect ":"
  return (x,ascii)

private def value : P ValueDef := do
  expect "let"
  if ← accept "rec" then
    return .recursive (← targets) (← sepBy1 "and" (binding true expr))
  let make ← match ← peek with
    | .sym "inline" => next; pure ValueDef.inline
    | .sym "lem_transform" => next; pure ValueDef.transform
    | _ => pure ValueDef.plain
  return make (← targets) (← binding false expr)

private def classDef : P DeclNode := do
  let isInline ← accept "inline"
  expect "("
  let x ← name
  let p ← param
  expect ")"
  let methods ← someItems (atSym "val") do
    expect "val"
    let ts ← targets
    let (n,ascii) ← specName
    return Method.mk ts n ascii (← ty)
  expect "end"
  return .classDef isInline x p methods

private def instanceDef (isDefault : Bool) : P DeclNode := do
  let q ← quantification true
  expect "("
  let cls ← path
  let arg ← instanceArg
  expect ")"
  let ds ← someItems (atSym "let") value
  expect "end"
  return .instanceDef isDefault q cls arg ds

private def relation : P Relation := do
  expect "["
  let id ← name
  expect ":"
  let sch ← scheme
  if ← accept "]" then return ⟨id, sch, none, none, []⟩
  let witness ← if ← accept "witness" then do
      expect "type"
      pure (some (← name))
    else pure none
  expect ";"
  let check ← if ← accept "check" then do
      let x ← name
      expect ";"
      pure (some x)
    else pure none
  let fs ← if ← atSym "]" then pure [] else sepBy1 ";" namedType
  expect "]"
  return ⟨id, sch, witness, check, fs⟩

private def rule : P Rule := do
  let id ← name
  expect ":"
  expect "forall"
  let bs ← many (do return (← nameStart) || (← atSym "(")) do
    if ← nameStart then return (← name, none)
    expect "("
    let (x,t) ← namedType
    expect ")"
    return (x, some t)
  expect "."
  let premise ← expr
  expect "==>"
  return ⟨id, bs, premise, ← name, ← fieldArgs⟩

private def modules (action : ModuleAction) : P DeclNode := do
  if ← nameStart then return .modules action (← someItems nameStart path)
  let ts ← targets
  let ids ← someItems (do return (← peek) matches .backend _) backend
  return .backendModules action ts ids

private def claim (kind : ClaimKind) : P DeclNode := do
  let ts ← targets
  let x ← name
  expect ":"
  return .claim kind ts x (← expr)

private def declaration (nested : P (List Decl)) : P Decl := located do
  match ← peek with
  | .sym "let" => return .value (← value)
  | .sym "val" =>
    next
    let (x,ascii) ← specName
    return .spec x ascii (← scheme)
  | .sym "type" => next; return .types (← sepBy1 "and" typeDef)
  | .sym "module" =>
    next
    let x ← name
    unless x.val.toList.head?.any Char.isUpper do
      throw ⟨x.span,"module name must begin with an uppercase letter"⟩
    expect "="
    if ← accept "struct" then
      let body ← nested
      expect "end"
      return .moduleDef x body
    return .moduleAlias x (← path)
  | .sym "open" =>
    next
    modules (if ← accept "import" then .openImport else .openOnly)
  | .sym "include" =>
    next
    modules (if ← accept "import" then .includeImport else .includeOnly)
  | .sym "import" => next; modules .importOnly
  | .sym "class" => next; classDef
  | .sym "instance" => next; instanceDef false
  | .sym "default_instance" => next; instanceDef true
  | .sym "indreln" =>
    next
    return .relations (← targets) (← sepBy1 "and" relation) (← sepBy1 "and" rule)
  | .sym "declare" => next; return .directive (← directive)
  | .sym "assert" => next; claim .assertion
  | .sym "lemma" => next; claim .lemma
  | .sym "theorem" => next; claim .theorem
  | _ => expected "a Lem declaration"

private def declarations : Nat → P (List Decl)
  | 0 => exhausted
  | n+1 => fun s =>
    let more : P Bool := do return !((← peek) matches .eof | .sym "end")
    let item : P Decl := do
      let d ← declaration (declarations n)
      let _ ← accept ";;"
      return d
    someItems more item s

def file : P (List Decl) := do
  let ds ← declarations (← remaining)
  unless (← peek) == .eof do expected "end of file"
  return ds

end Silmaril.Logic.Lem.Surface.Parser
