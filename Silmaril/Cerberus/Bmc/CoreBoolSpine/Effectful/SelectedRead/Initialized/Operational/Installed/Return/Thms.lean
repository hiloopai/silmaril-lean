module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Return.Defs
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Thms
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Return.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed

open Core.Dynamics

/-- Extend an installed execution through reader return, the optional
annotation merge and the terminal transition without another memory label. -/
theorem Execution.finish {v : Signed} {b : Bool} {s : State} {ls : Labels} {env : Env}
    {m : Mem.Concrete.State} (h : Execution v b s ls env m) : Completion v b s ls env m :=
  Proofs.finish h

/-- For each pair of literals, a finite path from Core startup reaches a
halt. On false the terminal value is still an unspecified integer. -/
theorem complete (v : Signed) (b : Bool) : ∃ s ls env m, Completion v b s ls env m := by
  obtain ⟨s, ls, env, m, h⟩ := execute v b
  exact ⟨s, ls, env, m, h.finish⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed
