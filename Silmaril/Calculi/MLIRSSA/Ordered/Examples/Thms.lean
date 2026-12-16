module

public import Silmaril.Calculi.MLIRSSA.Ordered.Examples.Defs
public import Silmaril.SSA.MLIR.Institution.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Examples.Memory

/-! # A valid load rewrite and the limits of a return-only comparison -/

public section

namespace Silmaril.MLIRSSA.Ordered.Examples

open Silmaril.MLIR.MemRef (Buffer Word)

theorem forward_correct (n : Nat) :
    MLIR.MemRef.run (storeLoad n) = MLIR.MemRef.run (forward n) :=
  Proofs.forward_correct n

theorem forward_validated (n : Nat) :
    (interpretation (memory n)).interpP (lowerMemory (storeLoad n)) =
      (interpretation (memory n)).interpP (lowerMemory (forward n)) :=
  (memory_satisfaction _ _).2 (forward_correct n)

theorem forward_fails :
    run (writeOnly 1) (ofStraight (storeLoad 1)) ≠ run (writeOnly 1) (ofStraight (forward 1)) :=
  Proofs.forward_fails

theorem write_ne_skip : MLIR.MemRef.run (write 1) ≠ MLIR.MemRef.run (skip 1) :=
  Proofs.write_ne_skip

/-- Every translation into the pure expression-block grammar at a common
empty result profile identifies these two different buffer transformers. -/
theorem empty_yields_obstruction {regions : Bool} {S : MLIR.Institution.Signature regions}
    {k : Nat} {Γ : Fin k → S.Ty} {Δ : Fin 0 → S.Ty}
    (T : MLIR.MemRef.Block 1 [args 1] [] → MLIR.Institution.Block S Γ Δ) :
    T (write 1) = T (skip 1) ∧ MLIR.MemRef.run (write 1) ≠ MLIR.MemRef.run (skip 1) :=
  ⟨funext fun i => Fin.elim0 i, write_ne_skip⟩

variable {n : Nat} (w : Word) (i : Fin n) (s : Buffer n)

theorem branch_skip :
    eval (writeOnly n) (lower (branch n)) (switchInputs 0 w i) s = .inr (.nil, s) := by
  erw [eval_lower]
  rfl

theorem branch_write :
    eval (writeOnly n) (lower (branch n)) (switchInputs 1 w i) s =
      .inr (.nil, ⟨Function.update s.cell i w⟩) := by
  erw [eval_lower]
  rfl

/-- The read faults even though its result is discarded. The write survives. -/
theorem branch_fault :
    eval (writeOnly n) (lower (branch n)) (switchInputs 2 w i) s =
      .inl ((), ⟨Function.update s.cell i w⟩) := by
  erw [eval_lower]
  rfl

end Silmaril.MLIRSSA.Ordered.Examples
