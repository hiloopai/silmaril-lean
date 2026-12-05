module

public import Silmaril.Compiler.C.PureSpec.Defs
public import Silmaril.Prelude.ShiftCount.Defs

/-! Typed scalar projection of a C17 loop with a shift assignment in its test. -/

@[expose] public section

namespace Silmaril.Compiler.C.PureSpec.ShiftCountLoop

open Silmaril.Compile.C.Sem

/-- The supported body has a u64 formal, a signed i32 counter with a literal
initializer, a test `(v >>= shift) != 0`, a counter postincrement and a
return of the counter. The body inside the braces is inert. -/
structure Program where
  initial : Int
  shiftMinusOne : Fin 63
  deriving DecidableEq, Repr

def Program.shift (p : Program) : Nat := p.shiftMinusOne + 1

abbrev Program.radix (p : Program) : Nat := Prelude.ShiftCount.radix p.shiftMinusOne

abbrev Program.increments (p : Program) (v : Nat) : Nat :=
  Prelude.ShiftCount.increments p.shiftMinusOne v

/-- Execute the typed shift test and signed postincrement with C0 scalar
semantics. The recursion budget counts tests, including the final test. -/
def Program.runFrom (p : Program) : Nat → Int → Int → Except C0.Stop Int
  | 0, _, _ => .error .outOfFuel
  | budget + 1, v, i => do
    let q ← C0.arith .shr 8 false v p.shift
    if q = 0 then return i
    let next ← C0.arith .add 4 true i 1
    p.runFrom budget q next

def Program.run (p : Program) (budget : Nat) (args : List Int) : Except C0.Stop Int :=
  match args with
  | [v] =>
    if Scalar.u64.inRange v && Scalar.i32.inRange p.initial then p.runFrom budget v p.initial
    else .error (.unsupported "scalar input or initializer outside its declared type")
  | _ => .error (.unsupported "expected one scalar argument")

end Silmaril.Compiler.C.PureSpec.ShiftCountLoop
