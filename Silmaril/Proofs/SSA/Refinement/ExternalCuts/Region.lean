module

public import Silmaril.SSA.Refinement.ExternalCuts.Region.Defs
public import Silmaril.SSA.Refinement.ExternalCuts.Transfer.Thms

/-!
# Nonblocking transfer in the standard SC model

Neel Krishnaswami's standard machine discharges I0. The partial typing
clause here still means the released segment condition.
-/

public section

namespace SSA.ExternalCuts.Proofs

open Designated.Ref Designated.SC Designated.SC.Std Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sigD16}
  {ξ : Comp Γ} {k : Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : Fx}

/-- The released partial validity and `nb` effect imply both readings. -/
theorem nb_of_effect (hv : CValidReg L r P) (he : CEffReg (effSem 𝔸) L r P ε)
    (hnb : ε.has .nb) : RegionNb r P ∧ RegionCuts .nb r P := by
  constructor
  · intro γ q hq D hD hp
    exact neverStuck_of_piSafe mt_not_blocked (safeD_univ (hv γ q hq D hD hp))
      (he .nb hnb γ q hq D hD hp)
  · intro γ q hq D hD hp
    exact generators_of_piSafe (safeD_univ (hv γ q hq D hD hp)) (he .nb hnb γ q hq D hD hp)

/-- The run reading transfers along one-way refinement. -/
theorem nb_of_refines (h : PoolLeAtR r r' P) (hn : RegionNb r' P) : RegionNb r P := by
  intro γ q hq D hD hp
  exact neverStuck_of_shows (h γ q hq D hD hp).2 (hn γ q hq D hD hp)

/-- The revised standard equation preserves the run reading in both directions. -/
theorem nb_iff (h : CEqReg (RunOrder.SC.Std.poolEq 𝔸) L r r' P) : RegionNb r P ↔ RegionNb r' P := by
  have H := (RunOrder.SC.Std.ceqReg_poolEq_iff.1 h).2.2
  exact ⟨nb_of_refines (fun γ q hq D hD hp => (H γ q hq D hD hp).2),
    nb_of_refines (fun γ q hq D hD hp => (H γ q hq D hD hp).1)⟩

/-- For the external generator requirement it suffices that the lower
region can expose each forbidden cut to a joint wait test. -/
theorem cuts_of_refines (h : PoolLeAtR r r' P) (hn : RegionNb r' P) (hx : RegionExposes r P) :
    RegionCuts .nb r P := by
  intro γ q hq D hD hp
  exact generators_of_exposes (h γ q hq D hD hp).2 (hn γ q hq D hD hp) (hx γ q hq D hD hp)

end SSA.ExternalCuts.Proofs
