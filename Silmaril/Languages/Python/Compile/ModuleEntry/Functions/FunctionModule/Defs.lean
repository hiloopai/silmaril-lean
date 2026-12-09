module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.FunctionModule.Defs

/-! Checked module-level observations of a linked function's `__module__`. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FunctionModule

open Source (Expr Stmt Name Scope)
open Core.Closure (Failure Heap Value)

inductive Use (scope : Scope) where
  | textEq (expected : Core.Text)
  | isNone
  | bind (name : Name) (reference : GlobalReference scope name)

structure Plan (scope : Scope) where
  receiver : Name
  reference : GlobalReference scope receiver
  use : Use scope

def sourceExpr (receiver : Name) : Expr := .attribute (.name receiver) "__module__"

inductive Translation (scope : Scope) : Stmt → Plan scope → Prop where
  | textEq {receiver ref points text} (valid : Core.Text.ofPoints? points = some text) :
      Translation scope (.assert_ (.comparison (sourceExpr receiver) [(.eq, .text points)]) none)
        ⟨receiver, ref, .textEq text⟩
  | isNone {receiver ref} :
      Translation scope (.assert_ (.comparison (sourceExpr receiver) [(.is_, .none_)]) none)
        ⟨receiver, ref, .isNone⟩
  | bind {receiver ref name dest} :
      Translation scope (.assign name (sourceExpr receiver)) ⟨receiver, ref, .bind name dest⟩
  | bindTarget {receiver ref name dest} :
      Translation scope (.assignTargets [.name name] (sourceExpr receiver)) ⟨receiver, ref, .bind name dest⟩

def check? (scope : Scope) : (source : Stmt) → Option {plan // Translation scope source plan}
  | .assert_ (.comparison (.attribute (.name receiver) "__module__") [(.eq, .text points)]) none => do
    let ref ← globalReference? scope receiver
    match h : Core.Text.ofPoints? points with
    | some text => some ⟨⟨receiver, ref, .textEq text⟩, .textEq h⟩
    | none => none
  | .assert_ (.comparison (.attribute (.name receiver) "__module__") [(.is_, .none_)]) none => do
    let ref ← globalReference? scope receiver
    some ⟨⟨receiver, ref, .isNone⟩, .isNone⟩
  | .assign name (.attribute (.name receiver) "__module__") => do
    let ref ← globalReference? scope receiver
    let dest ← globalReference? scope name
    some ⟨⟨receiver, ref, .bind name dest⟩, .bind⟩
  | .assignTargets [.name name] (.attribute (.name receiver) "__module__") => do
    let ref ← globalReference? scope receiver
    let dest ← globalReference? scope name
    some ⟨⟨receiver, ref, .bind name dest⟩, .bindTarget⟩
  | _ => none

/-- Read the object once and compare or bind the stored value. Equality is
limited to text and None; an arbitrary object's hooks are outside this plan. -/
def run {scope : Scope} (heap : Heap) (resolve : Name → Except Failure Value) (plan : Plan scope) :
    Except Failure (Option (Name × Value)) := do
  let receiver ← resolve plan.receiver
  let some saved := Core.Closure.FunctionModule.read heap receiver | throw .unsupportedPreparedCall
  match plan.use with
  | .bind name _ => return some (name, saved)
  | .isNone =>
    match saved with
    | .none => return none
    | _ => throw (.defined .assertionError)
  | .textEq expected =>
    match saved with
    | .text actual => if actual.points == expected.points then return none else throw (.defined .assertionError)
    | .none => throw (.defined .assertionError)
    | _ => throw .unsupportedPreparedCall

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FunctionModule
