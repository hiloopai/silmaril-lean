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

end Silmaril.Cerberus.Bmc.WitnessSmt.Staged
