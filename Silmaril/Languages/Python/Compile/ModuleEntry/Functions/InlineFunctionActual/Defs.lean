module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ImmediateLambda.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.FunctionAttributes.Defs

/-! A checked anonymous function actual and a plain attribute of the actual
linked return. The lambda is code plus fresh storage, not a call. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.InlineFunctionActual

open Source (Expr ScopeTree Stmt)
open Core.Closure (Failure Function Heap Value)

structure Site where
  outer : String
  inner : String
  field : String
  expected : Int

structure Plan where
  site : Site
  definition : ImmediateLambda.Definition

def positionalCall? : Expr → Option (Expr × List Expr)
  | .call callee inputs => some (callee, inputs)
  | .callWith callee inputs => inputs.mapM (fun (arg : Source.ArgumentKind × Expr) =>
      match arg with | (.positional, value) => some value | _ => none) |>.map (callee, ·)
  | _ => none

def check? (tree : ScopeTree) (index : Nat) : Stmt → Option Plan
  | .expression source => do
    let (.name "___assertEqual", [.attribute value field, expected]) ← positionalCall? source | none
    let (.name inner, [.lambda [] result]) ← positionalCall? value | none
    guard (Core.Closure.FunctionAttributes.plain field)
    let rhs ← integerLiteral? expected
    let definition ← ImmediateLambda.definitionWith? tree index ⟨[], result, [], expected⟩ true
    guard ((Compile.Closure.frameLayout definition.child.scope).captures == 0)
    return ⟨⟨"___assertEqual", inner, field, rhs⟩, definition⟩
  | _ => none

/-- Resolve the inner name before materializing the argument. The caller has
already saved the outer callable. Binding, invocation and return are separate
steps, and only the newly created argument gets an attribute slot. -/
def prepare (heap : Heap) (read : String → Except Failure Value) (site : Site) (template : Function) :
    Except Failure (Value × Function × Heap) := do
  let callee ← read site.inner
  let (actual, reached) := Core.Closure.FunctionAttributes.create heap template
  return (callee, actual, reached)

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.InlineFunctionActual
