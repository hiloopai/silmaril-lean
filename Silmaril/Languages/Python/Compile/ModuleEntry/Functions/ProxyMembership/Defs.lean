module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.Class.ProxyNamespace.Defs

/-! A checked assertion over the type namespace of a nonescaping class dictionary view. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ProxyMembership

open Source (Expr Stmt Name Scope)
open Core.Closure (Heap Value Failure)
open Core.Closure.Class.ProxyNamespace (viewType)

structure Test (scope : Scope) where
  receiver : Name
  reference : GlobalReference scope receiver
  key : Core.Text
  negated : Bool

def namespaceExpr (receiver : Name) : Expr :=
  .attribute (.attribute (.attribute (.name receiver) "__dict__") "__class__") "__dict__"

inductive Translation (scope : Scope) : Stmt → Test scope → Prop where
  | checked {name reference points key negated} (text : Core.Text.ofPoints? points = some key) :
      Translation scope (.assert_ (.comparison (.text points)
        [(if negated then .notIn else .in_, namespaceExpr name)]) none) ⟨name, reference, key, negated⟩

def check? (scope : Scope) : (source : Stmt) → Option {test // Translation scope source test}
  | .assert_ (.comparison (.text points) [(.in_, .attribute
      (.attribute (.attribute (.name name) "__dict__") "__class__") "__dict__")]) none => do
    let reference ← globalReference? scope name
    match text : Core.Text.ofPoints? points with
    | some key => some ⟨⟨name, reference, key, false⟩, .checked (reference := reference) (negated := false) text⟩
    | none => none
  | .assert_ (.comparison (.text points) [(.notIn, .attribute
      (.attribute (.attribute (.name name) "__dict__") "__class__") "__dict__")]) none => do
    let reference ← globalReference? scope name
    match text : Core.Text.ofPoints? points with
    | some key => some ⟨⟨name, reference, key, true⟩, .checked (reference := reference) (negated := true) text⟩
    | none => none
  | _ => none

def test {scope : Scope} (heap : Heap) (read : Name → Except Failure Value) (plan : Test scope) :
    Except Failure Bool := do
  let receiver ← read plan.receiver
  let kind ← viewType heap receiver
  return kind.contains plan.key != plan.negated

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ProxyMembership
