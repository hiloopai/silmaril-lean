module

public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms
public import Silmaril.SSA.Refinement.PoolSwitch.TwoLocks.Thms

/-!
# Two lock acquisitions after Neel Krishnaswami's switch

Silmaril consequences of the standard-model soundness theorem in *ssa-v2*.
See `docs/ssa/ssa-v2/krishnaswami-run-order.md`.
-/

public section

namespace SSA.RunOrder.SC.Std

open Designated.SC.Std (eff effSem ax specs)
open scoped ProdAlg

/-- Keep the same equality on runs across revisions. -/
theorem poolEq_eq_poolEqR (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    poolEq 𝔸 = Designated.SC.Std.poolEqR 𝔸 := rfl

namespace TwoLocks

open Designated.Ref.PoolSwitch.TwoLocks (pre post left right valid fails not_sat)

/-- The two tables give different answers even with identical semantic parameters. -/
theorem separates :
    (poolEq ℕ).SatRun (effSem ℕ) (eff ℕ) (ax ℕ) true ∧
    ¬ (poolEq ℕ).Sat (effSem ℕ) (eff ℕ) (ax ℕ) true :=
  ⟨sat_poolEq_proved, not_sat _ _ _⟩

/-- No revised law with valid premises swaps these acquisitions. -/
theorem not_law :
    ¬ RunOrder.Ref.CLaw (eff ℕ) (ax ℕ) (fun j => j.Valid (effSem ℕ)) true post left right pre :=
  fun h => fails (ceqReg_poolEq_iff.1 (sat_poolEq_proved h valid.1 valid.2.1)).2.2

/-- No derivation using rules sound in the standard model can perform this swap. -/
theorem not_derivable {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hDet : R true .det → (poolEq ℕ).DetSound (effSem ℕ))
    (hU : R true .fixUnif → (poolEq ℕ).Unif) :
    ¬ RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) R (.eqReg true post left right pre) :=
  fun h => fails (CEq.poolEqAtR_std hDet hU h).2.2

end TwoLocks

end SSA.RunOrder.SC.Std
