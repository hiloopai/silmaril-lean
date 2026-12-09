module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # Bounded left-associated additions on a single module call result -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NullaryIntegerActual

open Core.Closure (Layout Slot Value Failure IntegerAugment)
open Core.Closure.Executor (Body)

structure Plan where
  callee : Source.Name
  first : Int
  second : Option Int

def nullaryName? : Source.Expr → Option Source.Name
  | .call (.name name) [] | .callWith (.name name) [] => some name
  | _ => none

def check? : Source.Expr → Option Plan
  | .binary .add left right => do
    let last ← integerLiteral? right
    match left with
    | .binary .add call first => return ⟨← nullaryName? call, ← integerLiteral? first, some last⟩
    | call => return ⟨← nullaryName? call, last, none⟩
  | _ => none

def Plan.addends (plan : Plan) : List Int := plan.first :: plan.second.toList

def addExact (left : Value) (right : Int) : Except Failure Value :=
  IntegerAugment.add.eval left (.int right)

def Plan.settle (plan : Plan) (value : Value) : Except Failure Value :=
  plan.addends.foldlM addExact value

/-- The caller's private result slot receives the real return, and both
literal operations reuse it. No lookup or call is repeated. -/
def Plan.emit {layout : Layout} (plan : Plan) (destination scratch : Slot layout)
    (next : Body layout) : Body layout :=
  let body := plan.addends.foldr (fun n tail =>
    Body.store scratch (.literal (.int n)) (.store destination (.augment .add destination scratch) tail)) next
  .call destination (.readGlobal plan.callee) [] body

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NullaryIntegerActual
