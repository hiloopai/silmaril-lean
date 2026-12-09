module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs
public import Silmaril.Languages.Python.Core.Closure.Iterator.Collect.Defs

/-! # Checked module generator-function profile

Simple positional formals, uncaptured local slots, a straight-line suite
with flat range loops and integer-guarded while loops, and `yield` statements
or assignments to one lexical local. Captured cells are not lowered to private locals.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Generator

open Silmaril.Languages.Python.Source
open Silmaril.Languages.Python.Compile.Closure (frameLayout)

abbrev Program := Core.Closure.Generator.Definition
abbrev Step := Core.Closure.Generator.Step
abbrev Read := Core.Closure.Generator.Read
abbrev Clause := Core.Closure.Generator.Clause

def localSlot (scope : Scope) (name : Name) : Option Nat := do
  let .local index ← (Compile.Closure.Body.lowerSlot scope name).toOption.map Subtype.val | none
  return index.val

def read (scope : Scope) : Expr → Option Read
  | .integer value => some (.literal (.int value))
  | .none_ => some (.literal .none)
  | .text points => (Core.Text.ofPoints? points).map (fun text => .literal (.text text))
  | .name name => (localSlot scope name).map .local
  | _ => none

def append (scope : Scope) (receiver : Name) (rhs : Expr) : Option Step :=
  return .append (← localSlot scope receiver) (← read scope rhs)

def globalName (scope : Scope) (name : Name) : Bool :=
  scope.access name == some .implicitGlobal || scope.access name == some .declaredGlobal

def positionals (arguments : List (ArgumentKind × Expr)) : Option (List Expr) :=
  arguments.mapM fun | (.positional, expression) => some expression | _ => none

def callAssign (scope : Scope) (target : Nat) (name : Name) (arguments : List Expr) : Option Step := do
  unless globalName scope name && !arguments.isEmpty do none
  return .callAssign target name (← arguments.mapM (read scope))

def assign (scope : Scope) (name : Name) (rhs : Expr) : Option Step := do
  let target ← localSlot scope name
  match rhs with
  | .list_ [] => return .emptyList target
  | .yield_ value => return .yieldAssign target (← read scope (value.getD .none_))
  | .call (.name name) arguments => callAssign scope target name arguments
  | .callWith (.name name) arguments => callAssign scope target name (← positionals arguments)
  | expression => return .assign target (← read scope expression)

def step (scope : Scope) : Stmt → Option Step
  | .assign name value | .assignTargets [.name name] value => assign scope name value
  | .augAssign name .add value => return .add (← localSlot scope name) (← read scope value)
  | .expression (.yield_ value) => (read scope (value.getD .none_)).map .yieldValue
  | .expression (.call (.name "___assertEqual") [left, right])
  | .expression (.callWith (.name "___assertEqual") [(.positional, left), (.positional, right)]) => do
    unless globalName scope "___assertEqual" do none
    return .assertEqual "___assertEqual" (← read scope left) (← read scope right)
  | .expression (.call (.attribute (.name receiver) "append") [argument])
  | .expression (.callWith (.attribute (.name receiver) "append") [(.positional, argument)]) => append scope receiver argument
  | _ => none

def rangeOperands : Expr → Option (List Expr)
  | .call (.name "range") arguments => some arguments
  | .callWith (.name "range") arguments => positionals arguments
  | _ => none

def clause (scope : Scope) : Stmt → Option Clause
  | .for_ (.name name) source body [] => do
    unless globalName scope "range" do none
    let operands ← rangeOperands source
    if operands.isEmpty || operands.length > 3 then none else
      return .eachRange (← localSlot scope name) (← operands.mapM (read scope)) (← body.mapM (step scope))
  | .while_ (.comparison left [(.lt, right)]) body [] =>
    return .whileLess (← read scope left) (← read scope right) (← body.mapM (step scope))
  | statement => (step scope statement).map .step

def check (scope : Scope) (name : Name) (parameters : List Parameter) (body : List Stmt) : Option Program := do
  unless scope.context.containsYield && scope.cells.isEmpty && scope.captures.isEmpty &&
      parameters.all Compile.Closure.Body.fixed do none
  let positional ← parameters.mapM fun formal => localSlot scope formal.name
  let code ← body.mapM (clause scope)
  return ⟨name, (frameLayout scope).locals, positional, code⟩

open Core.Closure.Executor

inductive ListSource (scope : Scope) : Expr → IdentityList.Source → Prop where
  | named {name} (reference : GlobalReference scope name) :
      ListSource scope (.name name) (.named name)
  | call {name} (reference : GlobalReference scope name) :
      ListSource scope (.call (.name name) []) (.nullary name)
  | callWith {name} (reference : GlobalReference scope name) :
      ListSource scope (.callWith (.name name) []) (.nullary name)

def listSource? (scope : Scope) : (source : Expr) → Option {input // ListSource scope source input}
  | .name name => (globalReference? scope name).map fun reference => ⟨.named name, .named reference⟩
  | .call (.name name) [] => (globalReference? scope name).map fun reference => ⟨.nullary name, .call reference⟩
  | .callWith (.name name) [] => (globalReference? scope name).map fun reference => ⟨.nullary name, .callWith reference⟩
  | _ => none

/-- Only a module assertion against a closed integer list is admitted here.
The source proof does not resolve the producer ahead of execution. -/
inductive ListAssertion (scope : Scope) : Stmt → IdentityList.Assertion → Prop where
  | equal {target outer source elements integers} (producer : ListSource scope outer source)
      (expected : elements.mapM Compile.ModuleEntry.integerLiteral? = some integers)
      (bounded : elements.length ≤ 64) :
      ListAssertion scope (.assert_ (.comparison (.identityList target outer) [(.eq, .list_ elements)]) none)
        ⟨source, integers.map .int⟩

def listAssertion? (scope : Scope) : (statement : Stmt) → Option {plan // ListAssertion scope statement plan}
  | .assert_ (.comparison (.identityList _ outer) [(.eq, .list_ elements)]) none => do
    let source ← listSource? scope outer
    if bounded : elements.length ≤ 64 then
      match expected : elements.mapM Compile.ModuleEntry.integerLiteral? with
      | some integers => some ⟨⟨source.val, integers.map .int⟩, .equal source.property expected bounded⟩
      | none => none
    else none
  | _ => none

/-- Only the ordered pair of named operands at the module equality helper:
no filters, arbitrary element expressions, or calls as the iterable. -/
inductive ListEqualityCall (scope : Scope) : Stmt → IdentityList.EqualityCall → Prop where
  | named {left target iterable}
      (helper : GlobalReference scope IdentityList.EqualityCall.callee)
      (first : GlobalReference scope left) (outer : GlobalReference scope iterable) :
      ListEqualityCall scope
        (.expression (.callWith (.name IdentityList.EqualityCall.callee)
          [(.positional, .name left), (.positional, .identityList target (.name iterable))]))
        ⟨left, iterable⟩

def listEqualityCall? (scope : Scope) : (statement : Stmt) → Option {plan // ListEqualityCall scope statement plan}
  | .expression (.callWith (.name "___assertEqual")
      [(.positional, .name left), (.positional, .identityList _ (.name iterable))]) => do
    let helper ← globalReference? scope IdentityList.EqualityCall.callee
    let first ← globalReference? scope left
    let outer ← globalReference? scope iterable
    return ⟨⟨left, iterable⟩, .named helper first outer⟩
  | _ => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Generator
