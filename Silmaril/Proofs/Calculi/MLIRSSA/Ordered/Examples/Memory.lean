module

public import Silmaril.Calculi.MLIRSSA.Ordered.Examples.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Examples.Proofs

open Silmaril.MLIR.MemRef (Buffer Word)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)

theorem forward_correct (n : Nat) :
    MLIR.MemRef.run (storeLoad n) = MLIR.MemRef.run (forward n) := by
  funext env s
  rcases env with ⟨xs, u⟩
  cases xs with | cons w xs =>
  cases xs with | cons r xs =>
  cases xs with | cons i xs =>
  simp only [MLIR.MemRef.run, storeLoad, forward, storeThen, Code.runStraightLine]
  let updated : Buffer n := ⟨Function.update s.cell i w⟩
  change ((.cons (Function.update s.cell i w i) .nil : Data (memory n) (MLIR.MemRef.wordPorts n)), updated) = _
  erw [Function.update_self]
  rfl

theorem write_ne_skip : MLIR.MemRef.run (write 1) ≠ MLIR.MemRef.run (skip 1) := by
  intro h
  have e := congrFun (congrFun h (inputs 1 0)) ⟨fun _ => 0⟩
  have bad := congrArg (fun p => p.2.cell 0) e
  change (1 : Word) = 0 at bad
  exact (by decide : (1 : Word) ≠ 0) bad

theorem forward_fails :
    run (writeOnly 1) (ofStraight (storeLoad 1)) ≠ run (writeOnly 1) (ofStraight (forward 1)) := by
  intro eq
  have bad := congrFun (congrFun eq (inputs 1 0)) ⟨fun _ => 0⟩
  exact Bool.false_ne_true (congrArg (fun x => match x with | .ok .. => true | .error .. => false) bad)

end Silmaril.MLIRSSA.Ordered.Examples.Proofs
