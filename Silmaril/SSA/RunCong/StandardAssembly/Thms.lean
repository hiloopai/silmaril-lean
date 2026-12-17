module

public import Silmaril.SSA.RunCong.StandardAssembly.Defs

/-!
# All standard pool laws for the original SC judgment

Silmaril specialization of Neel Krishnaswami’s corrected `satOrder_std_ofTrees`.
See `docs/ssa/ssa-v2/comparisons/standard-pool-assembly.md`.
-/

public section

namespace SSA.Designated.SC.Std

open SSA.Designated.Ref

/-- Both flags of the standard law family hold for pool equality under the
single-witness reading of determinacy. Each law retains its typing premises
and run validity of its endpoints. No law record is required from the caller. -/
theorem _root_.SSA.SC.Std.satOrder_std_single {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] (b : Bool) :
    (poolEqRuns 𝔸).SatOrder (eff 𝔸) (ax 𝔸) b :=
  satOrder_std_ofTrees SSA.RunForkOrder.stdForkLaws poolRoLawsTrees_std roEndsTot_std
    (fun h hv hv' => PoolRelRuns.Reg.equivRet (ceqReg_ax_runs h hv hv'))
    (fun P _ r hv hv' => PoolRelRuns.Reg.equivRet (ceqReg_observeDiscard_runs P r hv hv')) b

export _root_.SSA.SC.Std (satOrder_std_single)

end SSA.Designated.SC.Std
