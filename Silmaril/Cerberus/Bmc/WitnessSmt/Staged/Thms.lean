module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Defs
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.Staged.Correctness

public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.Staged

open Silmaril.Logic.Smt

/-- Decode the same selector/clock cells and check the original witness and
ordinary CAT verdicts in the same model. -/
theorem decode {n : Nat} {x : Fixed n} (c : Compiled x) {ρ : Model} (h : (script x c).Holds ρ) :
    ∃ hr : @InRange n ρ, Represents ρ (WitnessSmt.decode ρ hr) ∧ Passes x (WitnessSmt.decode ρ hr) :=
  Proof.decode c h

/-- A passing witness extends to the staged definitions without changing
any encoded selector or clock. -/
theorem extend {n : Nat} {x : Fixed n} (c : Compiled x) (w : Choices n) (h : Passes x w) :
    ∃ τ, (script x c).Holds τ ∧ FiniteGuarded.Staged.Agrees (declarations n) (encode w) τ :=
  Proof.extend c w h

/-- The staged script is satisfiable exactly when some finite choices pass the
original witness and ordinary CAT checks, as for the expanded `WitnessSmt.script`. -/
theorem script_sat_iff {n : Nat} {x : Fixed n} (c : Compiled x) :
    (script x c).Sat ↔ ∃ w : Choices n, Passes x w :=
  ⟨fun ⟨_, h⟩ => (decode c h).elim fun _ h => ⟨_, h.2⟩,
    fun ⟨w, h⟩ => (extend c w h).elim fun τ h => ⟨τ, h.1⟩⟩

end Silmaril.Cerberus.Bmc.WitnessSmt.Staged
