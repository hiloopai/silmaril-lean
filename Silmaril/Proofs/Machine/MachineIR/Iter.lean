module

public import Silmaril.Machine.MachineIR.Iter

public section
namespace Silmaril.Proofs.Machine.MachineIR
open Silmaril.Machine.MachineIR

private theorem dispatch_readback (Γ : _root_.SSA.Ctx Iter.sig) (t : Table) :
    Iter.readback (Iter.dispatch Γ t) = some (SSA.dispatch t) := by
  induction t generalizing Γ with
  | nil => rfl
  | cons entry t ih =>
    obtain ⟨pc, row⟩ := entry
    simp [Iter.dispatch, Iter.readback, ih, SSA.dispatch]

theorem program_readback (Γ : _root_.SSA.Ctx Iter.sig) (t : Table) (k : Nat) :
    Iter.readback (Iter.program Γ t k) = some (SSA.program t k) := by
  induction k generalizing Γ with
  | zero => rfl
  | succ k ih => simp [Iter.program, Iter.readback, dispatch_readback, ih, SSA.program]

end Silmaril.Proofs.Machine.MachineIR
