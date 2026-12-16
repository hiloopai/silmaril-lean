module

import Silmaril.SSA.Refinement.PoolSwitch.Standard.Thms
import Silmaril.SSA.Refinement.PoolSwitch.RA.Thms
import Silmaril.SSA.Refinement.PoolSwitch.TwoLocks.Thms
import Silmaril.SSA.KrishnaswamiPoolLawsR.Std.EqPoolRThr.Thms
import Silmaril.SSA.KrishnaswamiPoolLawsR.Std.EqPoolRNoEff.Thms

/-!
Use Neel Krishnaswami's equations on runs *before* the change of law table.
See `docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md`.
-/

namespace SSA.Designated.SC.Std

open _root_.SSA.Designated.Ref PoolSwitch
open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- All region and label equations are compared. The witnesses of strictness are regions.
example : equations (teqEq 𝔸) ⊂ equations (poolEq 𝔸) :=
  ssubset_trans teq_ssubset_poolR poolR_ssubset_pool

-- This equation preserves the unit predicate for every π even though the equality
-- does not preserve the full effect clause for π. No law-satisfaction premise.
example (π : Pred) :
    (CUnitReg π (CTm.choice (lockL (𝔸 := 𝔸)) lockLR) Assn.top ↔
     CUnitReg π (lockLR (𝔸 := 𝔸)) Assn.top) ∧ ¬ (poolEqR 𝔸).KeepsEffAt (effSem 𝔸) π :=
  ⟨CEqReg.unit_iffR equivariantD16 noInventD16 Heap.w1 localActD16 lockL_le_poolR π,
   not_keepsEffAt_poolEqR π⟩

-- The unit fact survives even when the half-lock order comparison fails.
example (π : Pred) :
    CUnitReg π (CTm.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre ∧
      ¬ CEqReg (poolEqR 𝔸) n1Ty (CTm.choice n1L n1R) n1R n1Pre :=
  ⟨n1_unit π, n1_not_leR⟩

-- A standard instance where the old satisfaction hypothesis cannot be supplied.
example : ¬ (poolEqR ℕ).Sat (effSem ℕ) (eff ℕ) (ax ℕ) true :=
  TwoLocks.not_sat _ _ _

end SSA.Designated.SC.Std
