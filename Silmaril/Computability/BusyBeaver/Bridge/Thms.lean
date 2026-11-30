module

public import Silmaril.Computability.BusyBeaver.Bridge.Defs
public import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Bridge

public section

namespace Silmaril.Computability.BusyBeaver

variable {Q Γ : Type} [Inhabited Γ] (m : Machine Q Γ)

instance Machine.configGraph_deterministic : m.configGraph.Deterministic :=
  Proofs.configGraph_deterministic m

theorem Machine.configGraph_runFrom_iff (n : Nat) (c d : Config Q Γ) :
    m.configGraph.MTr (some c) (List.replicate n ()) (some d) ↔ m.runFrom n c = some d :=
  Proofs.configGraph_runFrom_iff m n c d

theorem Machine.configGraph_firstHaltFrom_iff (n : Nat) (c : Config Q Γ) :
    m.configGraph.MTr (some c) (List.replicate n ()) none ↔ m.FirstHaltFrom c n :=
  Proofs.configGraph_firstHaltFrom_iff m n c

variable [Inhabited Q]

@[simp] theorem Config.initial_toTM0 :
    (Machine.initial : Config Q Γ).toTM0 = Turing.TM0.init [] := rfl

theorem Machine.tm0_step_eq_none_iff (c : Config Q Γ) :
    Turing.TM0.step m.toTM0 c.toTM0 = none ↔ m.step c = none :=
  Proofs.tm0_step_eq_none_iff m c

theorem Machine.tm0_two_steps (c : Config Q Γ) :
    (Turing.TM0.step m.toTM0 c.toTM0).bind (Turing.TM0.step m.toTM0) =
      (m.step c).map Config.toTM0 :=
  Proofs.tm0_two_steps m c

theorem Machine.tm0_run_even (n : Nat) (c : Config Q Γ) :
    ((fun s => s.bind (Turing.TM0.step m.toTM0))^[2 * n]) (some c.toTM0) =
      (m.runFrom n c).map Config.toTM0 :=
  Proofs.tm0_run_even m n c

/-- The two executions first halt at corresponding instruction boundaries. There are `2 * n`
successful TM0 microsteps before the undefined attempt at step `2 * n + 1`. -/
theorem Machine.firstHaltFrom_iff_tm0 (n : Nat) (c : Config Q Γ) :
    let advance := fun (s : Option (Turing.TM0.Cfg Γ (TM0State Q))) =>
      s.bind (Turing.TM0.step m.toTM0)
    m.FirstHaltFrom c (n + 1) ↔
      (advance^[2 * n]) (some c.toTM0) ≠ none ∧ (advance^[2 * n + 1]) (some c.toTM0) = none :=
  Proofs.firstHaltFrom_iff_tm0 m n c

end Silmaril.Computability.BusyBeaver
