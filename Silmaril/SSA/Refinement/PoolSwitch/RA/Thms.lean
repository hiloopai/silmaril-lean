module

public import Silmaril.SSA.Refinement.PoolSwitch.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoalsR.Thms
import Silmaril.Proofs.SSA.Refinement.PoolSwitch.RA

/-!
# Law satisfaction for the SC run equality underlying an RA machine

Silmaril supplement to Neel Krishnaswami's §4.14(c). The imported
`eqPoolR`, `CEqReg.ctxEq_raR` and `CDerOn.ctxEq_thr_raR_of_sat` are his.
-/

public section

namespace SSA.Designated.Ref.PoolSwitch

open _root_.SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W Mem : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} (R : SSA.RAV.Over I.Mt Mem)

variable {𝓔 : CEffAlg T} {Ax : CAx T}
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx in
/-- Under (I0) the swap law is exactly the remaining condition for the old table. -/
theorem sat_eqPoolR_ra_iff (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    (eqPoolR (T := T) R).Sat (effStd R) 𝓔 Ax true ↔ ValidSwaps T :=
  Proofs.sat_eqPoolR_ra_iff R @hAx hnb

end SSA.Designated.Ref.PoolSwitch
