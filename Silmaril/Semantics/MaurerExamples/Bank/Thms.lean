module

public import Silmaril.Semantics.MaurerExamples.Bank.Defs
import Silmaril.Proofs.Semantics.MaurerExamples.Regions
import Silmaril.Proofs.Semantics.MaurerExamples.Accumulate

/-! Exact regions for a computer operation and a machine program with an observable result. -/

public section

namespace Silmaril.Semantics.MaurerExamples.Bank

/-- Only the destination can change, including when the operands alias. -/
theorem add_outputRegion (x y : Nat) :
    computer.outputRegion (exec (.add x y)) = {some y} :=
  Proofs.Semantics.MaurerExamples.add_outputRegion x y

/-- Both operands influence the updated destination. The preserved flag is excluded. -/
theorem add_inputRegion (x y : Nat) :
    computer.inputRegion (exec (.add x y)) = {some x, some y} :=
  Proofs.Semantics.MaurerExamples.add_inputRegion x y

/-- Observing the reply has a different dependency from observing the output region. -/
theorem add_reply_support (x y : Nat) :
    computer.support (machine.reply (.add x y)) = {none} :=
  Proofs.Semantics.MaurerExamples.add_reply_support x y

/-- Complete final memory and reply sequence, including the case of zero additions. -/
theorem accumulate_spec (x y k : Nat) (h : x ≠ y) (s : State) :
    let n := (regs s).val y + k * (regs s).val x
    machine.run (accumulate x y k) s = state (n != 0) (write (regs s) y n) ∧
    machine.replies (accumulate x y k) s = List.replicate k (flag s) ++ [n != 0] :=
  Proofs.Semantics.MaurerExamples.accumulate_spec x y k h s

/-- Aliasing the two operands doubles the destination at each addition. -/
theorem accumulate_self_spec (y k : Nat) (s : State) :
    let n := 2 ^ k * (regs s).val y
    machine.run (accumulate y y k) s = state (n != 0) (write (regs s) y n) ∧
    machine.replies (accumulate y y k) s = List.replicate k (flag s) ++ [n != 0] :=
  Proofs.Semantics.MaurerExamples.accumulate_self_spec y k s

/-- The same state computation in the original operation alphabet. -/
theorem run_accumulate_ops (x y k : Nat) (h : x ≠ y) (s : State) :
    let n := (regs s).val y + k * (regs s).val x
    computer.run ((accumulate x y k).map operation) s =
      state (n != 0) (write (regs s) y n) :=
  (machine.run_eq _ _).symm.trans (accumulate_spec x y k h s).1

end Silmaril.Semantics.MaurerExamples.Bank
