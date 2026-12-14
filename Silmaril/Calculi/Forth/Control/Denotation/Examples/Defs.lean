module

public import Silmaril.Calculi.Forth.Control.Denotation.Tree.Defs
public import Silmaril.Calculi.Forth.Control.Examples.Defs

/-! # Infinite interaction and stateful countdown -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Examples

open Elgot Isotope.LambdaSSA Isotope.LambdaSSA.Semantics

/-- Each reply is the operand of the next request. There is no outward label. -/
def reactive : Region Unit :=
  .cfg (.br 0 (.var 0)) 1 fun _ => .br 0 (.op () (.var 0))

/-- Branch back to the same block without issuing a request. -/
def silent : Region Unit :=
  .cfg (.br 0 (.var 0)) 1 fun _ => .br 0 (.var 0)

universe v

/-- Use the countdown's existing poll and its world update. Undefined
operands have no result in the erased interpretation. -/
def pollM {m : Type → Type v} [Monad m] [Iterate m] :
    Erasure.Primitive (StateT Nat m) Unit Nat :=
  fun f x s => match Control.Examples.poll f x s with
    | some reply => pure reply
    | none => ITree.Interpret.bottom

end Silmaril.Calculi.Forth.Control.Denotation.Examples
