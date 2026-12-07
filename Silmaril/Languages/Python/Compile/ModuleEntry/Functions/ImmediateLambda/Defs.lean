module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs

/-! # Anonymous fixed-arity calls in module assertions

The candidate is transient: no source name is introduced for the lambda.
Its body is checked in the analyzed child scope, not the module scope.
Only scalar returns without nested calls are selected here.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ImmediateLambda

open Source (ArgumentKind Expr ScopeTree Stmt)
open Compile.Closure (frameLayout)

structure Site where
  parameters : List Source.Parameter
  result : Expr
  inputs : List (ArgumentKind × Expr)
  expected : Expr

def site? : Stmt → Option Site
  | .assert_ (.comparison (.call (.lambda params result) args) [(.eq, expected)]) none =>
    some ⟨params, result, args.map (.positional, ·), expected⟩
  | .assert_ (.comparison (.callWith (.lambda params result) args) [(.eq, expected)]) none =>
    some ⟨params, result, args, expected⟩
  | _ => none

/-- Globals remain live reads, but this profile does not invoke Python from
inside the return operand. The ordinary executor owns arithmetic failures. -/
def scalarReturn {layout : Core.Closure.Layout} : Compile.Closure.Body.Expr layout → Bool
  | .integer _ | .boolean _ | .read _ | .globalName _ => true
  | .add left right | .mul left right => scalarReturn left && scalarReturn right
  | _ => false

structure Definition where
  child : ScopeTree
  parameters : Core.Closure.Parameters (frameLayout child.scope)
  result : Compile.Closure.Body.Expr (frameLayout child.scope)

def definitionWith? (tree : ScopeTree) (index : Nat) (site : Site) (allowNone : Bool) : Option Definition := do
  unless site.parameters.all Compile.Closure.Body.fixed do none
  let child ← tree.children[index]?
  unless child.scope.context.path == tree.scope.context.path ++ [index] &&
      child.scope.context.kind == .function && !child.scope.context.containsYield &&
      child.children.isEmpty do none
  let parameters ← (Compile.Closure.Body.checkParameters child.scope site.parameters).toOption
  if allowNone && (site.result matches .none_) then
    return ⟨child, parameters.val, .none⟩
  let result ← (Compile.Closure.Body.lowerReturnExpr child.scope true site.result).toOption
  unless scalarReturn result.val do none
  return ⟨child, parameters.val, result.val⟩

def definition? (tree : ScopeTree) (index : Nat) (site : Site) : Option Definition :=
  definitionWith? tree index site false

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ImmediateLambda
