module

public import Silmaril.Calculi.Forth.Control.Defs

/-! # A recursive countdown with a captured argument and a changing world -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Examples

open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

def readInput : Env Nat := fun _ => .atom 42

def poll : Op Nat Unit Nat
  | _, .atom 0, s => some (.inl .unit, s + 1)
  | _, .atom (n + 1), s => some (.inr (.atom n), s + 1)
  | _, _, _ => none

def polls : Instr Nat Unit Nat := fun f x s y t => poll f x s = some (y, t)

/-- In the stop arm index one holds the current counter and index two
the captured original argument. Label two skips one internal block. -/
def blocks : Fin 1 → Region Unit := fun _ =>
  .case (.op () (.var 0)) (.br 2 (.pair (.var 1) (.var 2))) (.br 0 (.var 0))

def countdown : Region Unit := .cfg (.br 0 (.var 0)) 1 blocks

def finish : Fin 2 → Region Unit := fun i =>
  if i.val = 0 then .br 0 .unit else .br 0 (.pair (.var 0) (.var 1))

def execute (p : Program Nat Unit) (xs : List (Cell Nat)) : Option (Effects.Reply (Cell Nat) Nat) :=
  match Effects.run rules (handler readInput poll) 128 (.start p xs 10) with
  | .inl r => some r
  | .inr _ => none

end Silmaril.Calculi.Forth.Control.Examples
