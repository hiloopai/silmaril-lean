module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Unpack.Defs

/-! # A single starred module name and a closed integer tuple

Check the complete RHS and fixed arity before constructing a plan. The
residual is a fresh list, including when the fixed names consume all items.
The target visits name stores from left to right, including repetitions.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual

open Source (Expr Name Scope Stmt Target)

structure TargetNames where
  before : List Name
  starred : Name
  after : List Name

inductive Pattern (scope : Scope) : List Target → TargetNames → Prop where
  | middle {name rest names} (target : GlobalReference scope name) (tail : Unpack.Names scope rest names) :
      Pattern scope (.starredName name :: rest) ⟨[], name, names⟩
  | fixed {name rest names} (target : GlobalReference scope name) (tail : Pattern scope rest names) :
      Pattern scope (.name name :: rest) { names with before := name :: names.before }

def pattern? (scope : Scope) : (targets : List Target) → Option {names // Pattern scope targets names}
  | .starredName name :: rest => do
    let reference ← globalReference? scope name
    let tail ← Unpack.names? scope rest
    return ⟨⟨[], name, tail.val⟩, .middle reference tail.property⟩
  | .name name :: rest => do
    let reference ← globalReference? scope name
    let tail ← pattern? scope rest
    return ⟨{ tail.val with before := name :: tail.val.before }, .fixed reference tail.property⟩
  | _ => none

structure Plan where
  names : TargetNames
  values : List Int
  fits : names.before.length + names.after.length ≤ values.length
  bounded : values.length ≤ 12

def Plan.restCount (plan : Plan) : Nat := plan.values.length - plan.names.before.length - plan.names.after.length

def Plan.first (plan : Plan) : List Int := plan.values.take plan.names.before.length

def Plan.residual (plan : Plan) : List Int := (plan.values.drop plan.names.before.length).take plan.restCount

def Plan.last (plan : Plan) : List Int := (plan.values.drop plan.names.before.length).drop plan.restCount

inductive Translation (scope : Scope) : Stmt → Plan → Prop where
  | tuple {targets items plan} (target : Pattern scope targets plan.names)
      (source : items.mapM integerLiteral? = some plan.values) :
      Translation scope (.assignTargets [.tuple targets] (.tuple items)) plan
  | list {targets items plan} (target : Pattern scope targets plan.names)
      (source : items.mapM integerLiteral? = some plan.values) :
      Translation scope (.assignTargets [.list_ targets] (.tuple items)) plan

def checkParts? (scope : Scope) (targets : List Target) (items : List Expr) :
    Option {plan : Plan // Pattern scope targets plan.names ∧ items.mapM integerLiteral? = some plan.values} :=
  match items.mapM integerLiteral? with
  | none => none
  | some values => do
    let names ← pattern? scope targets
    if fits : names.val.before.length + names.val.after.length ≤ values.length then
      if bounded : values.length ≤ 12 then
        some ⟨⟨names.val, values, fits, bounded⟩, names.property, rfl⟩
      else none
    else none

def check? (scope : Scope) : (statement : Stmt) → Option {plan // Translation scope statement plan}
  | .assignTargets [.tuple targets] (.tuple items) =>
    (checkParts? scope targets items).map fun p => ⟨p.val, .tuple p.property.1 p.property.2⟩
  | .assignTargets [.list_ targets] (.tuple items) =>
    (checkParts? scope targets items).map fun p => ⟨p.val, .list p.property.1 p.property.2⟩
  | _ => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual
