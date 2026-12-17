module

public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoals.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_poolThreadLaws (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLaws T Es 𝓔 where
  forkJoin P Q c r hc := poolLaw_forkJoin hE hW1 P Q c r hc
  forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r := poolLaw_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r
  joinJoin a b r := poolLaw_joinJoin a b r
  detachFork a P Q c r := poolLaw_detachFork a P Q c r
  detachJoin a b r := poolLaw_detachJoin a b r
  detachDetach a b r := poolLaw_detachDetach a b r
  detachNewlock a R r := poolLaw_detachNewlock a R r
  detachAcquire a ℓ r := poolLaw_detachAcquire a ℓ r
  detachRelease a ℓ r := poolLaw_detachRelease a ℓ r
  detachDestroy a ℓ r := poolLaw_detachDestroy a ℓ r
  newlockDestroy R r := poolLaw_newlockDestroy hE hW1 R r
  acquireRelease R v r hv hv' := poolLaw_acquireRelease hE hW1 R v r hv hv'
  forkFirst := poolLaw_forkFirst hE hI hW1 hL
  forkPast := poolLaw_forkPast hE hI hW1 hL

end Ref

end SSA.RunOrder
