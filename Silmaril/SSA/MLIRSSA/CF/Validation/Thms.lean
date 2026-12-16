module

public import Silmaril.SSA.MLIRSSA.CF.Validation.Defs
import Silmaril.Proofs.SSA.MLIRSSA.CF.Validation.Soundness

public section

namespace Silmaril.MLIRSSA.CF.Validation

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Cfg)

variable {O P : OpSignature} {L K : List Width → Type} {I R : List Width}
  (g : Cfg O L I R) (ev : Eval O) (h : Cfg P K I R) (ew : Eval P) (n m : Nat)

theorem inputs_iff (I : List Width) (test : Env I → Bool) :
    allInputs I test = true ↔ ∀ x, test x = true :=
  Proofs.MLIRSSA.CF.Validation.inputs_iff I test

theorem equal_iff (x y : Env R) : equal x y = true ↔ x = y :=
  Proofs.MLIRSSA.CF.Validation.equal_iff x y

/-- Acceptance requires matching *successful* executions on every input. -/
theorem check_iff :
    check g ev h ew n m = true ↔ ∀ x, ∃ y, g.run ev n x = some y ∧ h.run ew m x = some y :=
  Proofs.MLIRSSA.CF.Validation.check_iff g ev h ew n m

/-- The budgets limit the certificate search. The certified comparison is unbounded. -/
theorem sound (cert : check g ev h ew n m = true) (x : Env I) (y : Env R) :
    (∃ k, g.run ev k x = some y) ↔ (∃ k, h.run ew k x = some y) :=
  Proofs.MLIRSSA.CF.Validation.sound g ev h ew n m cert x y

end Silmaril.MLIRSSA.CF.Validation
