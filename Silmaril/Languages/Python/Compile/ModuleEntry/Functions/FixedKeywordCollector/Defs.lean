module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordCollector.Defs
public import Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread.Defs

/-! # Checked module definitions and explicit calls for fixed keyword collectors -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FixedKeywordCollector

open Source (ArgumentKind Parameter Scope ScopeTree Stmt)
open Compile.Closure (frameLayout)
open Core.Closure (ParameterSlot Parameters Slot)
open Core.Closure.Call.FixedKeywordCollector (Signature)
open Core.Closure.Call.KeywordSpread (Inputs Group Mapping)
open Core.Module.Dictionary (Argument Entry)

inductive BodyPlan (layout : Core.Closure.Layout) where
  | returnMembers (members : List (Slot layout))
  | checkedBody (code : Compile.Closure.Body.Code layout)

structure Definition where
  child : ScopeTree
  signature : Signature
  parameters : Parameters (frameLayout child.scope)
  body : BodyPlan (frameLayout child.scope)

/-- Fixed positional-or-keyword formals and trailing `**`, with optional `*args`. -/
def mappingSignature? (name : String) (declaration : List Parameter) : Option Signature := do
  let collector ← declaration.getLast?
  let .varKeyword := collector.kind | none
  let leading := declaration.dropLast
  let rest := leading.getLast?.filter fun parameter => match parameter.kind with
    | .varPositional => true
    | _ => false
  let fixed := if rest.isSome then leading.dropLast else leading
  unless (!fixed.isEmpty || rest.isSome) && fixed.length ≤ 4 && fixed.all Compile.Closure.Body.savedIntFormal &&
      rest.all (fun parameter => parameter.defaultValue.isNone && parameter.annotation.isNone) &&
      collector.defaultValue.isNone && collector.annotation.isNone do none
  let saved ← Compile.Closure.Body.savedIntValues? fixed
  let defaults ← saved.mapM fun | .int value => some value | _ => none
  return ⟨name, fixed.map (·.name), defaults, rest.isSome, [], true⟩

/-- The bounded keyword-only profile has a leading named `*`, one or two
keyword-only locals, and an optional trailing `**`. It has no fixed prefix. -/
def keywordOnlySignature? (name : String) (declaration : List Parameter) : Option Signature := do
  let rest :: suffix := declaration | none
  let .varPositional := rest.kind | none
  let collector := suffix.getLast?.filter fun parameter => match parameter.kind with
    | .varKeyword => true
    | _ => false
  let keywords := if collector.isSome then suffix.dropLast else suffix
  unless rest.defaultValue.isNone && rest.annotation.isNone && !keywords.isEmpty && keywords.length ≤ 2 &&
      collector.all (fun parameter => parameter.defaultValue.isNone && parameter.annotation.isNone) do none
  let slots ← keywords.mapM fun parameter => do
    let .keywordOnly := parameter.kind | none
    unless parameter.annotation.isNone do none
    let saved ← parameter.defaultValue.mapM Compile.ModuleEntry.integerLiteral?
    return (parameter.name, saved)
  return ⟨name, [], [], true, slots, collector.isSome⟩

def checksCollectors (positional keyword : String) : List Stmt → Bool
  | [] => true
  | [.return_ (some (.integer _))] | [.return_ (some .none_)] => true
  | .assert_ (.comparison (.name name) [(.eq, .tuple items)]) none :: rest =>
    name == positional && items.length ≤ 8 && items.all (fun item => (Dictionary.atom? item).isSome) &&
      checksCollectors positional keyword rest
  | .assert_ (.comparison (.name name) [(.eq, .dictionary items)]) none :: rest =>
    name == keyword && items.length ≤ 8 && checksCollectors positional keyword rest
  | _ => false

/-- Reuse the lexical body compiler for bounded, message-free assertions on the
actual collector slots. In particular, fallthrough is a real linked return. -/
def assertionBody? (child : ScopeTree) (names : List String) (body : List Stmt) :
    Option (Compile.Closure.Body.Code (frameLayout child.scope)) := do
  let [positional, keyword] := names | none
  unless !body.isEmpty && body.length ≤ 4 && checksCollectors positional keyword body do none
  return (← (Compile.Closure.Body.lowerBody child 0 body).toOption).val

/-- Return-profile and assertion-profile definitions share the same lexical
parameter layout and ordinary frame binder. -/
def definition? (child : ScopeTree) (name : String) (declaration : List Parameter)
    (body : List Stmt) : Option Definition := do
  let signature ← (mappingSignature? name declaration).orElse (fun _ => keywordOnlySignature? name declaration)
  let names := declaration.map (·.name)
  unless child.scope.context.parameters == names do none
  let slots ← names.mapM fun parameter => do
    let some ⟨.local slot, _⟩ := (Compile.Closure.Body.lowerSlot child.scope parameter).toOption | none
    return (ParameterSlot.local slot : ParameterSlot (frameLayout child.scope))
  let body ← if signature.fixed.isEmpty && signature.keywordOnly.isEmpty &&
      signature.collectPositionals && signature.collectKeywords then
    (assertionBody? child names body).map BodyPlan.checkedBody
  else do
    let [.return_ (some (.tuple items))] := body | none
    let returned ← items.mapM fun | .name member => some member | _ => none
    unless returned == names do none
    pure (BodyPlan.returnMembers (slots.map ParameterSlot.slot))
  if unique : slots.Nodup then
    return ⟨child, signature, ⟨slots, unique⟩, body⟩
  else none

inductive Target where
  | store (destination : String)
  | check (helper : String) (expected : List Core.Module.TupleDispatch.Element)
  | assertNone

structure CallSite where
  target : Target
  callee : String
  inputs : Inputs

def mapping? (scope : Scope) : Source.Expr → Option Mapping
  | .dictionary items => do
    unless items.length ≤ 8 do none
    let fields ← items.mapM fun (key, value) => do
      let key ← key
      return (← Dictionary.argument? scope key, ← Dictionary.argument? scope value)
    return .display fields
  | source => (Dictionary.argument? scope source).map .operand

def groups? (scope : Scope) : List (ArgumentKind × Source.Expr) → Option (List Group)
  | [] => some []
  | (.keyword name, source) :: rest => do
    let value ← Dictionary.argument? scope source
    match ← groups? scope rest with
    | .explicit items :: tail => return .explicit ((name, value) :: items) :: tail
    | tail => return .explicit [(name, value)] :: tail
  | (.unpackMapping, source) :: rest => do
    return .spread (← mapping? scope source) :: (← groups? scope rest)
  | _ => none

/-- Named positionals precede keyword groups. A spread display is evaluated
and constructed before the merge; its source pairs are not call keywords. -/
def inputs? (scope : Scope) (arguments : List (ArgumentKind × Source.Expr)) : Option Inputs := do
  unless arguments.length ≤ 8 do none
  let named := arguments.filterMap fun | (.keyword name, _) => some name | _ => none
  unless decide named.Nodup do none
  let positional := arguments.takeWhile fun | (.positional, _) => true | _ => false
  let inputs ← positional.mapM fun (_, value) => Dictionary.argument? scope value
  let groups ← groups? scope (arguments.drop positional.length)
  return ⟨inputs, groups⟩

open Core.Module.TupleDispatch (Element) in
def expectedChild? : Source.Expr → Option Element
  | .tuple items => do
    unless items.length ≤ 8 do none
    return .intTuple none (← items.mapM Compile.ModuleEntry.integerLiteral?)
  | source => (Compile.ModuleEntry.integerLiteral? source).map Element.int

def call? (scope : Scope) (collectors keywordOnly assertionCollectors : List String)
    (statement : Stmt) : Option CallSite := do
  if let some ⟨(destination, expr), _⟩ := Compile.Closure.Body.assignment? statement then
    let some (.name callee, arguments) := KeywordCollector.call? expr | none
    unless collectors.contains callee || keywordOnly.contains callee do none
    let _ ← globalReference? scope callee
    let _ ← globalReference? scope destination
    return ⟨.store destination, callee, ← inputs? scope arguments⟩
  else if let .assert_ (.comparison inner [(.is_, .none_)]) none := statement then
    let some (.name callee, arguments) := KeywordCollector.call? inner | none
    unless assertionCollectors.contains callee do none
    let _ ← globalReference? scope callee
    return ⟨.assertNone, callee, ← inputs? scope arguments⟩
  else
    let .expression expr := statement | none
    let some (.name helper, [(.positional, inner), (.positional, .tuple items)]) := KeywordCollector.call? expr | none
    let some (.name callee, arguments) := KeywordCollector.call? inner | none
    unless keywordOnly.contains callee && items.length ≤ 3 do none
    let _ ← globalReference? scope helper
    let _ ← globalReference? scope callee
    let expected ← items.mapM expectedChild?
    unless Core.Closure.TupleEquality.nestedLiteralProfile expected do none
    return ⟨.check helper expected, callee, ← inputs? scope arguments⟩

inductive Expected where
  | atom (value : Core.Module.Dictionary.Atom)
  | tuple (contents : List Core.Module.Dictionary.Atom)
  | dictionary (display : List Entry)

structure Indexed where
  callee : String
  receiver : String
  index : Int
  expected : Expected

/-- Check the syntax and defer the receiver and helper to live lookup. -/
def indexed? (scope : Scope) (tuples : List String) (statement : Stmt) : Option Indexed := do
  let .expression expr := statement | none
  let some (.name callee, [(.positional, .subscript (.name receiver) (.integer index)),
    (.positional, expected)]) := KeywordCollector.call? expr | none
  unless tuples.contains receiver do none
  let _ ← globalReference? scope callee
  let _ ← globalReference? scope receiver
  let rhs ← match expected with
    | .tuple items =>
      if items.length ≤ 8 then (items.mapM Dictionary.atom?).map Expected.tuple else none
    | .dictionary display => (display.mapM Dictionary.entry?).map Expected.dictionary
    | source => (Dictionary.atom? source).map Expected.atom
  return ⟨callee, receiver, index, rhs⟩

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FixedKeywordCollector
