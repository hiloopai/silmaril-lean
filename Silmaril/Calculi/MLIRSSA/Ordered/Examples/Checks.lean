module

public import Silmaril.Calculi.MLIRSSA.Ordered.Examples.Thms
meta import Silmaril.Calculi.MLIRSSA.Ordered.Examples.Defs

/-! Execute the generated λ_iter program, including each isolated arm. -/

namespace Silmaril.MLIRSSA.Ordered.Examples

private def observe (j : Fin 3) : Bool × MLIR.MemRef.Word :=
  match eval (writeOnly 1) (lower (branch 1)) (switchInputs j 42 (0 : Fin 1)) ⟨fun _ => 0⟩ with
  | .inl (_, s) => (false, s.cell 0)
  | .inr (_, s) => (true, s.cell 0)

#guard observe 0 == (true, 0)
#guard observe 1 == (true, 42)
#guard observe 2 == (false, 42)

end Silmaril.MLIRSSA.Ordered.Examples
