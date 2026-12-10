module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Return.Defs
import Silmaril.Cerberus.Core.StepLemmas.Thms
import Silmaril.Cerberus.Core.Run.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Proofs

open Core Core.Dynamics Return

theorem finish {v : Signed} {b : Bool} {s : State} {ls : Labels} {env : Env} {m : Mem.Concrete.State}
    (h : Execution v b s ls env m) : Completion v b s ls env m := by
  have pop : Step (file v b) ls (bodyResult v b m) .tau (caller v b m) := by
    let own := CallReach.bodyLabels (readerBody v b)
    let k := [Frame.annotations [errnoWrite]]
    cases b
    · exact step_procedure_return _ _ m k own (value v false)
    · exact step_annotated_return _ _ _ (value v true) [slotRead v] own k
  have merge : if b then Step (file v b) ls (caller v b m) .tau (beforeHalt v b m)
      else caller v b m = beforeHalt v b m := by
    cases b
    · exact rfl
    · exact step_merge_annotations _ _ _ (value v true) [slotRead v] [errnoWrite] []
  have terminal : Step (file v b) ls (beforeHalt v b m)
      (.terminal (.defined (value v b))) (halted v b m) :=
    step_terminal_annotations _ _ _ _ _
  have tail : (lts (file v b) ls).MTr (bodyResult v b m) (suffix v b) (halted v b m) := by
    cases b
    · exact .stepL pop (.stepL terminal .refl)
    · exact .stepL pop (.stepL merge (.stepL terminal .refl))
  have empty : MemoryTrace.events (suffix v b) = [] := by cases b <;> rfl
  have rest : MemoryTrace.Run (file v b) ls (bodyResult v b m) [] (halted v b m) :=
    ⟨_, tail, empty⟩
  refine ⟨h, pop, merge, terminal, tail, empty, ?_, terminal_no_step _ _ _ [] _⟩
  simpa only [List.append_nil] using h.whole.trans rest

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Proofs
