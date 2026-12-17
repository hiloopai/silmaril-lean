module

public import Silmaril.SSA.RoundSides.Transfer.Defs
import Silmaril.Proofs.SSA.RoundSides.Transfer.Fit
import Silmaril.Proofs.SSA.RoundSides.Transfer.Names

/-! The scope of (X-one) in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Transfer

/-- The observer learns names only from the cut and its recorded actions. -/
theorem visible : PoolScripts.Visible script cut := Proofs.visible

/-- The initial configuration and observer are named at the cut. -/
theorem known : Known (script.test cut) cut start (script.atPos cut 0) := Proofs.known

/-- The parent's handle and observer's run token together match the donor entry. -/
theorem fits : Fits Std.Fml.sem start (script.frame 0) := ⟨_, Proofs.initial_fit⟩

end SSA.Pool.RoundSides.Transfer
