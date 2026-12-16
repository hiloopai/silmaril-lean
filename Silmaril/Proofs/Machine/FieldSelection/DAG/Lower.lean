module

public import Silmaril.Machine.FieldSelection.DAG.Defs
import Silmaril.Machine.FieldSelection.Thms
import Silmaril.SSA.SelectionDAG.Thms

public section
namespace Silmaril.Proofs.Machine.FieldSelection.DAG
open Silmaril.Machine.FieldSelection Silmaril.Machine.FieldSelection.DAG
open Silmaril.SSA.Selection

private theorem execute_seed (k : Literal) (dst : Nat) (s : Regs) :
    Silmaril.SSA.SelectionDAG.execute (seed k dst).select s = some (write s dst k.bits) := by
  rw [Silmaril.SSA.SelectionDAG.DAG.execute_select]
  rfl

theorem run_select (r : Recipe) (i : Input) (n : Nat) :
    r.select.run i n = (r.getter.run i n).map (r.image i) := by
  simp only [Plan.run, Getter.run, Recipe.select, execute_seed, Option.bind_some, diamond_run]
  by_cases fuel : 3 ≤ n
  · simp only [fuel, ↓reduceIte, Plan.arm, Getter.arm, loadSI_eq]
    cases field i.mem (i.di r.getter.base) r.getter.offset <;>
      by_cases hp : i.di r.getter.base = 0#64 <;>
        simp [hp, Plan.merge, install, Packet.put, Recipe.image, write]
  · simp [fuel]

theorem observe_select (r : Recipe) (i : Input) (n : Nat) :
    r.select.observe i n = r.getter.run i n := by
  unfold Plan.observe
  rw [run_select]
  by_cases hp : i.di r.getter.base = 0#64 <;>
    simp [Recipe.select, Recipe.image, hp, Function.comp_def, project_install]

end Silmaril.Proofs.Machine.FieldSelection.DAG
