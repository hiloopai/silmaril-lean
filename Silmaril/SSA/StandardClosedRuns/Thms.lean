module

public import Silmaril.SSA.StandardClosedRuns.Equations.Thms
public import Silmaril.SSA.StandardClosedRuns.Institution.Thms
import Silmaril.Proofs.SSA.StandardClosedRuns.Allocation

/-! Standard SC consequences of Neel Krishnaswami's *ssa-v2* (T3), 990f4482.
See `docs/ssa/ssa-v2/comparisons/standard-closed-runs.md`. -/

public section

namespace SSA.StandardClosedRuns

open Designated.SC.Std

/-- The only extended outcome of allocation, read and free is seven in the
original heap. No private name is visible. The initial heap can be nonempty. -/
theorem prog3_outPlus {A : Type} [DecidableEq A] [Infinite A] (w : Heap A) :
    (model A).Mt.withSched.outPlus (run (St.init ((prog3 (𝔸 := A)).den ()).forget)) w =
      some {some (some (Nom.Res.mk ∅ (Val.num 7, w)))} :=
  Proofs.prog3_outPlus w

end SSA.StandardClosedRuns
