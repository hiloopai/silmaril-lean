module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.FunctionAttributes.Defs

/-! Checked writes to ordinary published functions. Syntax selects the
profile; the reached object, not the original name or its code, owns the write. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FunctionAttributeStore

open Source (Expr Stmt Name Scope)
open Core.Closure (Failure Heap Value)

/-- Plain definitions, and simple syntactic aliases of those names. This
is only an admission hint: rebinding and deletion stay runtime operations. -/
def candidates (body : List Stmt) : List Name :=
  let definitions := body.filterMap fun
    | .functionDef name _ _ | .assignTargets [.name name] (.lambda ..) | .assign name (.lambda ..) => some name
    | _ => none
  body.foldl (init := definitions) fun names statement =>
    match statement with
    | .assignTargets [.name name] (.name source) | .assign name (.name source) =>
      if names.contains source then name :: names else names
    | _ => names

inductive Operand (scope : Scope) where
  | literal (value : Int)
  | read (name : Name) (reference : GlobalReference scope name)

inductive OperandTranslation (scope : Scope) : Expr → Operand scope → Prop where
  | literal {source value} (checked : integerLiteral? source = some value) :
      OperandTranslation scope source (.literal value)
  | read {name} (reference : GlobalReference scope name) : OperandTranslation scope (.name name) (.read name reference)

def operand? (scope : Scope) : (source : Expr) → Option {operand // OperandTranslation scope source operand}
  | .name name => (globalReference? scope name).map fun reference => ⟨.read name reference, .read reference⟩
  | source => match checked : integerLiteral? source with
    | some value => some ⟨.literal value, .literal checked⟩
    | none => none

structure Plan (scope : Scope) where
  receiver : Name
  reference : GlobalReference scope receiver
  field : Name
  operand : Operand scope

inductive Translation (scope : Scope) : Stmt → Plan scope → Prop where
  | checked {receiver field source operand} (reference : GlobalReference scope receiver)
      (value : OperandTranslation scope source operand) :
      Translation scope (.assignTargets [.attribute (.name receiver) field] source)
        ⟨receiver, reference, field, operand⟩

def check? (scope : Scope) (names : List Name) : (source : Stmt) → Option {plan // Translation scope source plan}
  | .assignTargets [.attribute (.name receiver) field] source => do
    guard (names.contains receiver && Core.Closure.FunctionAttributes.plain field)
    let reference ← globalReference? scope receiver
    let value ← operand? scope source
    return ⟨⟨receiver, reference, field, value.val⟩, .checked reference value.property⟩
  | _ => none

def Operand.eval {scope : Scope} (read : Name → Except Failure Value) : Operand scope → Except Failure Value
  | .literal value => .ok (.int value)
  | .read name _ => read name

def run {scope : Scope} (heap : Heap) (read : Name → Except Failure Value) (plan : Plan scope) :
    Except Failure Heap := do
  let value ← plan.operand.eval read
  let receiver ← read plan.receiver
  Core.Closure.FunctionAttributes.write heap receiver plan.field value

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FunctionAttributeStore
