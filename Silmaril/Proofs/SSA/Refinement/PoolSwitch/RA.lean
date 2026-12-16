module

public import Silmaril.SSA.Refinement.PoolSwitch.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoalsR.Thms

/-! Apply the inner law and thread law proofs on the underlying SC machine. -/

public section

namespace SSA.Designated.Ref.PoolSwitch.Proofs

open _root_.SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W Mem : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} (R : SSA.RAV.Over I.Mt Mem)

variable {𝓔 : CEffAlg T} {Ax : CAx T}
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx in
theorem sat_eqPoolR_ra_iff (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    (eqPoolR (T := T) R).Sat (effStd R) 𝓔 Ax true ↔ ValidSwaps T := by
  have e := mach_equivariant_of_over R
  have i := mach_noInvent_of_over R
  have l := mach_localAct_of_over R
  apply sat_iff_validSwaps e i R.sc_w1 l
  · apply sat_ofPoolR_inner e i R.sc_w1 hnb l
    intro Γ ξ k L s s' P h hv hv'
    exact TEqAt.poolEqAtR e i R.sc_w1 hnb l (hAx h hv hv')
  · exact poolThreadLawsR e i R.sc_w1 l hnb (effStd R) 𝓔

end SSA.Designated.Ref.PoolSwitch.Proofs
