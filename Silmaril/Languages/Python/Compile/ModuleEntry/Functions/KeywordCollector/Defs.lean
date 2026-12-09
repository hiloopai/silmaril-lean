module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector.Defs

/-! # Closed direct mapping-collector lambdas at module scope -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordCollector

open Source (ArgumentKind Expr Scope ScopeTree Stmt)
open Compile.Closure (frameLayout)
open Core.Module.Dictionary (Argument Entry)

/-- Either retain the precise result reference or pass it to a live consumer
with a separately evaluated exact dictionary display. -/
inductive Consumer where
  | bind (name : String)
  | call (name : String) (display : List Entry)

structure Plan where
  consumer : Consumer
  child : ScopeTree
  parameters : Core.Closure.Parameters (frameLayout child.scope)
  body : Compile.Closure.Body.Code (frameLayout child.scope)
  inputs : List (String × Argument)

def call? : Expr → Option (Expr × List (ArgumentKind × Expr))
  | .call callee args => some (callee, args.map (.positional, ·))
  | .callWith callee args => some (callee, args)
  | _ => none

def consumer? (scope : Scope) (statement : Stmt) : Option (Consumer × Expr) := do
  if let some ⟨(name, value), _⟩ := Compile.Closure.Body.assignment? statement then
    let _ ← globalReference? scope name
    return (.bind name, value)
  else
    let .expression expr := statement | none
    let some (.name name, [(.positional, left), (.positional, .dictionary entries)]) := call? expr | none
    let _ ← globalReference? scope name
    let display ← entries.mapM Dictionary.entry?
    return (.call name display, left)

/-- The only child constructed by the admitted statement is the lambda
itself. Its body must resolve the sole mapping formal as an ordinary local
through the linked-body checker, not as a read in the caller's namespace. -/
def check? (tree : ScopeTree) (index : Nat) (statement : Stmt) : Option Plan := do
  let (consumer, expr) ← consumer? tree.scope statement
  let some (.lambda [formal] (.name result), arguments) := call? expr | none
  let .varKeyword := formal.kind | none
  unless formal.annotation.isNone && formal.defaultValue.isNone && result == formal.name &&
    arguments.length ≤ 8 do none
  let inputs ← arguments.mapM fun
    | (.keyword name, value) => (Dictionary.argument? tree.scope value).map (name, ·)
    | _ => none
  unless decide ((inputs.map Prod.fst).Nodup) do none
  let child ← tree.children[index]?
  unless child.scope.context.path == tree.scope.context.path ++ [index] &&
      child.scope.context.kind == .function && child.scope.context.parameters == [formal.name] do none
  let some ⟨.local slot, _⟩ := (Compile.Closure.Body.lowerSlot child.scope formal.name).toOption | none
  let body ← (Compile.Closure.Body.lowerBodyWith child true 0 [.return_ (some (.name result))]).toOption
  return ⟨consumer, child, ⟨[.local slot], by simp⟩, body.val, inputs⟩

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordCollector
