module

public import Silmaril.SSA.Refinement.PoolSwitch.Defs

/-! Isolate the sole additional thread law in Neel Krishnaswami's historical table. -/

public section

namespace SSA.Designated.Ref.PoolSwitch.Proofs

open _root_.SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}

theorem sat_iff_validSwaps
    (inner : (EqSem.poolR T hE hI hW1 hL).Sat Es 𝓔 Ax false)
    (threads : PoolThreadLawsR T Es 𝓔) :
    (EqSem.poolR T hE hI hW1 hL).Sat Es 𝓔 Ax true ↔ ValidSwaps T := by
  constructor
  · intro sat Γ ξ l L P v w r hv hv'
    exact (sat_poolR_iff hE hI hW1 hL).1 sat (.acquireAcquire v w r) hv hv'
  · intro swaps
    apply (sat_poolR_iff hE hI hW1 hL).2
    intro Γ ξ l L s s' P law hv hv'
    by_cases swap : IsAcquireAcquire s s'
    · obtain ⟨v, w, r, rfl, rfl⟩ := swap
      exact swaps v w r hv hv'
    · exact poolEqAtR_ofLaws threads ((sat_poolR_iff hE hI hW1 hL).1 inner) law swap hv hv'

end SSA.Designated.Ref.PoolSwitch.Proofs
