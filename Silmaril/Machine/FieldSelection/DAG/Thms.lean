module

public import Silmaril.Machine.FieldSelection.DAG.Defs
public import Silmaril.Machine.FieldSelection.Thms
import Silmaril.Proofs.Machine.FieldSelection.DAG.Lower

public section
namespace Silmaril.Machine.FieldSelection.DAG

/-- Exact register effects of seed, optional export and predecessor-selected PHI. -/
theorem Recipe.run_select (r : Recipe) (i : Input) (n : Nat) :
    r.select.run i n = (r.getter.run i n).map (r.image i) :=
  Proofs.Machine.FieldSelection.DAG.run_select r i n

theorem Recipe.image_frame (r : Recipe) (i : Input) (o : Observation) (x : Nat)
    (hd : x ≠ r.defaultReg) (hl : x ≠ r.loadedReg) (hr : x ≠ r.result) :
    (r.image i o).si x = i.si x := by
  unfold Recipe.image
  split <;> simp [install_frame, SSA.Selection.write, hd, hl, hr]

/-- Project the executed result register and read event, hiding scratch writes. -/
theorem Recipe.observe_select (r : Recipe) (i : Input) (n : Nat) :
    r.select.observe i n = r.getter.run i n :=
  Proofs.Machine.FieldSelection.DAG.observe_select r i n

theorem Recipe.recover_select (r : Recipe) : r.select.recover? = some r := by
  change recognize Recipe.select (some r) r.select = some r
  simp [recognize]

theorem Plan.select_recovered {t : Plan} {r : Recipe} (h : t.recover? = some r) :
    r.select = t :=
  recognize_sound Recipe.select _ h

/-- Execution of the supplied plan, including its load chain and PHI edges. -/
theorem Plan.observe_recovered {t : Plan} {r : Recipe} (h : t.recover? = some r)
    (i : Input) (n : Nat) : t.observe i n = r.getter.run i n := by
  rw [← Plan.select_recovered h, Recipe.observe_select]

end Silmaril.Machine.FieldSelection.DAG
