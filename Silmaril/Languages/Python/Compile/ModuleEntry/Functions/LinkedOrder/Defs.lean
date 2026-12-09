module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! Checked strict ordering of two ordinary instances of one exact class. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedOrder

open Source (Expr Stmt Scope Name)
open Core.Closure

inductive Direction where
  | lt | gt

def Direction.direct : Direction → String
  | .lt => "__lt__"
  | .gt => "__gt__"

def Direction.reflected : Direction → String
  | .lt => "__gt__"
  | .gt => "__lt__"

def direction? : Source.Comparison → Option Direction
  | .lt => some .lt
  | .gt => some .gt
  | _ => none

structure Operand (scope : Scope) where
  name : Name
  reference : GlobalReference scope name

inductive OperandTranslation (scope : Scope) : Expr → Operand scope → Prop where
  | construct {name : Name} (reference : GlobalReference scope name) :
      OperandTranslation scope (.callWith (.name name) []) ⟨name, reference⟩

def operand? (scope : Scope) : (expr : Expr) → Option {operand // OperandTranslation scope expr operand}
  | .callWith (.name name) [] => (globalReference? scope name).map fun proof => ⟨⟨name, proof⟩, .construct proof⟩
  | _ => none

structure Plan (scope : Scope) where
  direction : Direction
  left : Operand scope
  right : Operand scope

inductive Translation (scope : Scope) : Stmt → Plan scope → Prop where
  | checked {op : Source.Comparison} {direction : Direction} {lhs rhs : Expr} {first second : Operand scope}
      (comparison : direction? op = some direction)
      (left : OperandTranslation scope lhs first) (right : OperandTranslation scope rhs second) :
      Translation scope (.assert_ (.comparison lhs [(op, rhs)]) none) ⟨direction, first, second⟩

def check? (scope : Scope) : (source : Stmt) → Option {plan // Translation scope source plan}
  | .assert_ (.comparison lhs [(op, rhs)]) none => do
    let left ← operand? scope lhs
    let right ← operand? scope rhs
    match comparison : direction? op with
    | some direction => some ⟨⟨direction, left.val, right.val⟩, .checked comparison left.property right.property⟩
    | none => none
  | _ => none

def orderingName (name : String) : Bool := name == "__lt__" || name == "__gt__"

/-- No subtype precedence, custom slot overrides, or initializer can be
hidden behind this exact default class layout. -/
def liveOwner (heap : Heap) (owner : LinkedClass) : Except Failure LinkedClass := do
  let some live := heap.liveClassDefinition owner | throw .unsupportedClass
  unless live.base.isNone && live.hierarchy.isNone && live.metaclass.isNone && live.copiedNamespace.isNone &&
      live.hooks.isEmpty && !(live.attributes.any (Class.reserved ∘ Prod.fst)) &&
      (live.method.all (orderingName ∘ Prod.fst)) do
    throw .unsupportedClass
  return live

abbrev Read := Heap → Name → Except Failure Value

def Operand.evaluate {scope : Scope} (read : Read) (operand : Operand scope) : EStateM Failure Heap Value :=
  fun heap => match (read heap operand.name).bind (fun
    | .linkedClass owner => liveOwner heap owner
    | _ => .error .unsupportedClass) with
  | .error failure => .error failure heap
  | .ok owner => Executor.callLinkedClass .ordinary heap owner 0

structure Prepared where
  method : String
  function : Function
  receiver : LinkedInstance
  argument : LinkedInstance

def select (direction : Direction) (left right : LinkedInstance) (method : Option (String × Function)) :
    Except Failure Prepared := do
  let some (name, fn) := method | throw .unsupportedClass
  if name == direction.direct then return ⟨name, fn, left, right⟩
  if name == direction.reflected then return ⟨name, fn, right, left⟩
  throw .unsupportedClass

/-- Compare only after both reached operands have been evaluated once.
Selection uses their live exact type, not the spelling of either expression. -/
def prepare {scope : Scope} (read : Read) (plan : Plan scope) : EStateM Failure Heap Prepared := do
  let first ← plan.left.evaluate read
  let second ← plan.right.evaluate read
  fun heap => Executor.withHeap heap do
    let (.linkedInstance left, .linkedInstance right) := (first, second) | throw .unsupportedClass
    let (owner, _, _) ← Class.instanceParts heap left
    let (other, _, _) ← Class.instanceParts heap right
    unless owner.identity == other.identity do throw .unsupportedClass
    let live ← liveOwner heap owner
    select plan.direction left right live.method

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedOrder
