module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Semantics

/-! # Resource-aware observation of a signed Forth primitive -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Stock

open Silmaril.Calculi.Forth (Fault)
open Silmaril.Calculi.Forth.Concrete (Prim)
open Silmaril.Calculi.Forth.Variants

/-- On a known signed primitive the only invalid operand is a zero divisor. -/
def status : Fault → Status
  | .underflow => .underflow
  | .invalidOperand => .divZero
  | .unknown => .badOp

/-- Signed Forth wraps this quotient to MIN. The engine reports overflow. -/
def overflows : Prim → List Cell → Bool
  | .div, y :: x :: _ => x == 0x80000000 && y == -1
  | _, _ => false

/-- Expected result using ordinary signed Forth. Check capacity and allocation
only when the final stack is larger than the input. -/
def result (b : Bounds) (env : Machine.Env) (p : Prim) (xs : List Cell) :
    Except Status (List Cell) :=
  if overflows p xs then .error .divOverflow
  else (Signed.apply p xs).mapError status >>= checkGrowth b env xs.length

end Silmaril.Wasm.Execution.ForthEngine.Source.Stock
