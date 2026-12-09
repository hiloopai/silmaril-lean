module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs

/-! # Check exact literal unpacking into module names -/

@[expose] public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Unpack

open Source (Expr Scope Stmt Target)

mutual
/-- The RHS is closed and its intermediate sequence objects have no escaping
reference. Each unpack has exactly the required arity, and the emitted
writes visit nested targets from left to right, including repeated names. -/
inductive Match (scope : Scope) : Target → Expr → List (Action scope) → Prop where
  | name {name expression value} (reference : GlobalReference scope name)
      (literal : (exactScalarLiteral? expression).isSome = true)
      (operand : OperandTranslation scope expression value) :
      Match scope (.name name) expression [.assign name reference value.conditionalResult]
  | tupleToTuple {targets values actions} (items : Matches scope targets values actions) :
      Match scope (.tuple targets) (.tuple values) actions
  | tupleToList {targets values actions} (items : Matches scope targets values actions) :
      Match scope (.list_ targets) (.tuple values) actions
  | listToTuple {targets values actions} (items : Matches scope targets values actions) :
      Match scope (.tuple targets) (.list_ values) actions
  | listToList {targets values actions} (items : Matches scope targets values actions) :
      Match scope (.list_ targets) (.list_ values) actions

inductive Matches (scope : Scope) : List Target → List Expr → List (Action scope) → Prop where
  | nil : Matches scope [] [] []
  | cons {target value targets values actions remaining}
      (first : Match scope target value actions) (rest : Matches scope targets values remaining) :
      Matches scope (target :: targets) (value :: values) (actions ++ remaining)
end

mutual
def match? (scope : Scope) : (target : Target) → (source : Expr) →
    Option {actions // Match scope target source actions}
  | .name name, source => do
    let reference ← globalReference? scope name
    if literal : (exactScalarLiteral? source).isSome = true then
      let operand ← (lowerOperand scope source).toOption
      return ⟨[.assign name reference operand.val.conditionalResult], .name reference literal operand.property⟩
    else none
  | .tuple targets, .tuple values =>
    (matches? scope targets values).map fun items => ⟨items.val, .tupleToTuple items.property⟩
  | .list_ targets, .tuple values =>
    (matches? scope targets values).map fun items => ⟨items.val, .tupleToList items.property⟩
  | .tuple targets, .list_ values =>
    (matches? scope targets values).map fun items => ⟨items.val, .listToTuple items.property⟩
  | .list_ targets, .list_ values =>
    (matches? scope targets values).map fun items => ⟨items.val, .listToList items.property⟩
  | _, _ => none
termination_by target => sizeOf target

def matches? (scope : Scope) : (targets : List Target) → (values : List Expr) →
    Option {actions // Matches scope targets values actions}
  | [], [] => some ⟨[], .nil⟩
  | target :: targets, value :: values => do
    let first ← match? scope target value
    let rest ← matches? scope targets values
    return ⟨first.val ++ rest.val, .cons first.property rest.property⟩
  | _, _ => none
termination_by targets => sizeOf targets
end

inductive Translation (scope : Scope) : Stmt → List (Action scope) → Prop where
  | tuple {targets source actions} (checked : Match scope (.tuple targets) source actions) :
      Translation scope (.assignTargets [.tuple targets] source) actions
  | list {targets source actions} (checked : Match scope (.list_ targets) source actions) :
      Translation scope (.assignTargets [.list_ targets] source) actions

def check (scope : Scope) : (statement : Stmt) →
    Option {actions // Translation scope statement actions}
  | .assignTargets [.tuple targets] source =>
    (match? scope (.tuple targets) source).map fun checked => ⟨checked.val, .tuple checked.property⟩
  | .assignTargets [.list_ targets] source =>
    (match? scope (.list_ targets) source).map fun checked => ⟨checked.val, .list checked.property⟩
  | _ => none

/-- An unpack destination visits its module names in source order. -/
inductive Names (scope : Scope) : List Target → List String → Prop where
  | nil : Names scope [] []
  | cons {name targets names} (reference : GlobalReference scope name)
      (remaining : Names scope targets names) :
      Names scope (.name name :: targets) (name :: names)

def names? (scope : Scope) : (targets : List Target) → Option {names // Names scope targets names}
  | [] => some ⟨[], .nil⟩
  | .name name :: rest => do
    let reference ← globalReference? scope name
    let remaining ← names? scope rest
    return ⟨name :: remaining.val, .cons reference remaining.property⟩
  | _ => none

inductive Site (scope : Scope) : Stmt → Expr → List String → Prop where
  | tuple {targets source names} (checked : Names scope targets names) :
      Site scope (.assignTargets [.tuple targets] source) source names
  | list {targets source names} (checked : Names scope targets names) :
      Site scope (.assignTargets [.list_ targets] source) source names

def site? (scope : Scope) : (statement : Stmt) → Option {site : Expr × List String //
    Site scope statement site.1 site.2}
  | .assignTargets [.tuple targets] source =>
    (names? scope targets).map fun checked => ⟨(source, checked.val), .tuple checked.property⟩
  | .assignTargets [.list_ targets] source =>
    (names? scope targets).map fun checked => ⟨(source, checked.val), .list checked.property⟩
  | _ => none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Unpack
