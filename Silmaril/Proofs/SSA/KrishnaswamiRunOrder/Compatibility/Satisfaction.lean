module

public import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Derivations.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolR.Thms
public import Silmaril.SSA.Refinement.PoolSwitch.Defs

/-!
# The exact cost of satisfying Neel Krishnaswami's historical table on runs

Silmaril additions for *ssa-v2* §4.14. See `docs/ssa/ssa-v2/krishnaswami-run-order.md`.
-/

public section

namespace SSA.RunOrder.Ref

open Designated Designated.SC Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {E : EqSem T} {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}

/-- No assumptions on inner laws, thread laws, or blocked actions are needed for this equivalence. -/
theorem Proofs.historical_sat_poolR_iff
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSem.poolR T hE hI hW1 hL).Sat Es 𝓔 Ax true ↔
    (EqSem.poolR T hE hI hW1 hL).SatRun Es 𝓔 Ax true ∧ PoolSwitch.ValidSwaps T := by
  constructor
  · intro sat
    refine ⟨fun law => sat law.toHistorical, ?_⟩
    intro Γ ξ l L P v w r hv hv'
    exact (Designated.Ref.sat_poolR_iff hE hI hW1 hL).1 sat (.acquireAcquire v w r) hv hv'
  · rintro ⟨sat, swaps⟩
    apply (Designated.Ref.sat_poolR_iff hE hI hW1 hL).2
    intro Γ ξ l L s t P law hv hv'
    by_cases swap : IsAcquireAcquire s t
    · obtain ⟨v, w, r, rfl, rfl⟩ := swap
      exact swaps v w r hv hv'
    · apply (sat_poolR_iff hE hI hW1 hL).1 sat _ hv hv'
      cases law
      case acquireAcquire v w r => exact (swap ⟨v, w, r, rfl, rfl⟩).elim
      all_goals rule_by_tag SSA.RunOrder.Ref.CLaw <;> assumption

end SSA.RunOrder.Ref
