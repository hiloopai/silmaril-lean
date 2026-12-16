module

public import Silmaril.Dwarf.Location.Control.Defs
import Silmaril.Proofs.Dwarf.Location.Control.Code
import Silmaril.Proofs.Dwarf.Location.Control.Step
import Silmaril.Proofs.Dwarf.Location.Control.Execution

/-! # Executing and verifying a DWARF local expression with a step bound -/

public section

namespace Silmaril.Dwarf.Location.Control

/-- Every instruction starts at a unique offset below the end of the program. -/
theorem fetch_iff (p : Checked) (ip : Nat) (i : Instruction) :
    p.val.fetch ip = some i ↔ i ∈ p.val.code ∧ i.pos = ip :=
  Proofs.Dwarf.Location.Control.fetch_iff p ip i

/-- Every relative jump, including an untaken one, reaches an instruction or the end. -/
theorem target_spec (p : Checked) (i : Instruction) (d : Int)
    (mem : i ∈ p.val.code) (branch : i.op.displacement = some d) :
    let target := (i.next : Int) + d
    0 ≤ target ∧ (target = p.val.stop ∨ ∃ j, p.val.fetch target.toNat = some j) :=
  Proofs.Dwarf.Location.Control.target_spec p i d mem branch

/-- Successful binary evaluation obeys the arithmetic guards and operand order. -/
theorem arithmetic_iff (op : Arithmetic) (s : Size) (x y z : Nat) :
    op.apply s x y = .ok z ↔ op.Rel s x y z :=
  Proofs.Dwarf.Location.Control.arithmetic_iff op s x y z

/-- One interpreter step is equivalent to an instruction and its specified stack effect. -/
theorem step_iff (p : Checked) (m : Machine) (fb : Option Nat) (s t : State) :
    step p m fb s = .ok t ↔ Step p.val m fb s t :=
  Proofs.Dwarf.Location.Control.step_iff p m fb s t

/-- The runnable stack machine succeeds exactly on executions terminating within fuel. -/
theorem run_iff (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat) (s t : State) :
    run p m fb fuel s = .ok t ↔ ∃ n ≤ fuel, Execution p.val m fb n s t :=
  Proofs.Dwarf.Location.Control.run_iff p m fb fuel s t

/-- A successful local expression has a nonempty result from an empty initial stack. -/
theorem eval_iff (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat) (r : Result) :
    eval p m fb fuel = .ok r ↔ ∃ n ≤ fuel, Evaluates p.val m fb n r :=
  Proofs.Dwarf.Location.Control.eval_iff p m fb fuel r

/-- Acceptance requires a bounded execution and a matching independent local observation. -/
theorem check_iff (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat) (e : Expected) :
    check p m fb fuel e = .ok true ↔ TrueWithin p.val m fb fuel e :=
  Proofs.Dwarf.Location.Control.check_iff p m fb fuel e

/-- Increasing the budget preserves a recovered result. -/
theorem eval_more_fuel (p : Checked) (m : Machine) (fb : Option Nat) (r : Result)
    (a b : Nat) (h : eval p m fb a = .ok r) (le : a ≤ b) : eval p m fb b = .ok r := by
  obtain ⟨n, hn, trace⟩ := (eval_iff ..).mp h
  exact (eval_iff ..).mpr ⟨n, Nat.le_trans hn le, trace⟩

end Silmaril.Dwarf.Location.Control
