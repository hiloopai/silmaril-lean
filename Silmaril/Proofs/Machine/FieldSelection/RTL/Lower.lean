module

public import Silmaril.Machine.FieldSelection.RTL.Defs
import Silmaril.Machine.FieldSelection.Thms
import Silmaril.SSA.GimpleRTL.Thms

public section
namespace Silmaril.Proofs.Machine.FieldSelection.RTL
open Silmaril.Machine.FieldSelection Silmaril.Machine.FieldSelection.RTL
open Silmaril.SSA.Selection Silmaril.SSA.GimpleRTL

theorem run_expand (r : Recipe) (i : Input) (n : Nat) :
    r.expand.run i n = (r.getter.run i n).map (install i.si r.merged r.result) := by
  simp only [Plan.run, Getter.run, diamond_run, Recipe.expand]
  by_cases fuel : 3 ≤ n
  · simp only [fuel, ↓reduceIte, Plan.arm, Getter.arm, loadSI_eq]
    cases field i.mem (i.di r.getter.base) r.getter.offset <;>
      cases decide (i.di r.getter.base = 0) <;>
        simp [Assign.step_expand, Assign.step, Operand.read, install, Packet.put, write]
  · simp [fuel]

theorem observe_expand (r : Recipe) (i : Input) (n : Nat) :
    r.expand.observe i n = r.getter.run i n := by
  unfold Plan.observe
  rw [run_expand]
  simp [Recipe.expand, Assign.expand, Function.comp_def, project_install]

end Silmaril.Proofs.Machine.FieldSelection.RTL
