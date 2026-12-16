module

public import Silmaril.Calculi.MLIRSSA.CF.Institution.Thms
public import Silmaril.SSA.MLIRSSA.CF.Validation.Thms

/-! Using executable CF checks as certificates for native SSA executions. -/

public section

namespace Silmaril.MLIRSSA.CF.Validation

open MLIR.Pure (OpSignature)
open MLIR.Arith (Env)

variable {O P : OpSignature} {a : Interface} (g : Program O a) (h : Program P a)
  (M : Model O) (N : Model P) {n m : Nat}

/-- Validate lowering between different operation alphabets on the typed boundary. -/
theorem native_checked (cert : check g.2 M.eval h.2 N.eval n m = true)
    (x : Env a.inputs) (y : Env a.outputs) :
    jumps M.eval (native g.2) x 0 (wordPacket M.eval y) ↔
      jumps N.eval (native h.2) x 0 (wordPacket N.eval y) := by
  rw [native_iff, native_iff]
  exact sound _ _ _ _ n m cert x y

/-- A successful check gives full equality across any two compiled presentations. -/
theorem checked (p q : Presentation) (h : Program O a) (cert : check g.2 M.eval h.2 M.eval n m = true) :
    p.observe M (p.compile g) = q.observe M (q.compile h) := by
  rw [Presentation.observe_compile, Presentation.observe_compile]
  exact congrArg (Presentation.encoded M.eval)
    (funext fun x => funext fun y => propext (sound _ _ _ _ n m cert x y))

end Silmaril.MLIRSSA.CF.Validation
