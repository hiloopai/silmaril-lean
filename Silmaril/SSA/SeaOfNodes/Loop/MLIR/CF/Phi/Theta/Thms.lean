module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Execution.Thms
public import Silmaril.SSA.SeaOfNodes.Loop.Theta.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms

/-! Finite return agreement for the shared pure single-backedge bank profile. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi

open SeaOfNodes.MLIR (Word sourceInputs)
open Silmaril.MLIR.Arith (Env Width)

variable {Γ carried : List Width} {result : Width}
variable {entrySigs headerSigs : List (List (Diamond.Ty Width))}
variable {g : Program Γ carried result entrySigs headerSigs}

/-- At the same typed capture valuation, the Φ-driven CF loop and the actual
numbered θ return the same singleton word with independent finite witnesses. -/
theorem Rows.returns_iff_theta (rows : Rows g) (input : Env Γ) (value : Word result) :
    (∃ cfFuel, rows.run input cfFuel = some (.cons value .nil)) ↔
      ∃ thetaFuel, g.lowerTheta.run (thetaRuntime model) thetaFuel (sourceInputs input) =
        some (.cons value .nil) :=
  (exists_congr fun fuel => by rw [rows.run_eq input fuel]).trans
    ((lower_returns_iff g input value).symm.trans (g.lowerTheta_returns_iff model (sourceInputs input) value))

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi
