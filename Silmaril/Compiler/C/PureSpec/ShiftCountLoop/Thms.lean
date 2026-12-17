module

public import Silmaril.Compiler.C.PureSpec.ShiftCountLoop.Defs
import Silmaril.Proofs.Compiler.C.PureSpec.ShiftCountLoop

public section

namespace Silmaril.Compiler.C.PureSpec.ShiftCountLoop

open Silmaril.Compile.C.Sem

theorem runFrom_eq (p : Program) (fuel v : Nat) (i : Int)
    (steps : p.increments v < fuel) (nonneg : 0 ≤ i)
    (fits : i + (p.increments v : Int) < 2^31) :
    p.runFrom fuel v i = .ok (i + (p.increments v : Int)) :=
  Proofs.Compiler.C.PureSpec.ShiftCountLoop.runFrom_eq p fuel v i steps nonneg fits

end Silmaril.Compiler.C.PureSpec.ShiftCountLoop
