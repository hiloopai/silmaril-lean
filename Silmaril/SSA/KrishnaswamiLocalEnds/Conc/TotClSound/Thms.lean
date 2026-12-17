module

public import Silmaril.SSA.KrishnaswamiLocalEnds.Thread.PoolLocalEnds.Thms
public import Silmaril.SSA.KrishnaswamiLocalEnds.Conc.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.TotClSound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLocalEnds.Conc.TotClSound

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/TotClSound.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

namespace SSA.Vf103e7f4

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref (CJudg CEffAlg PoolThreadLawsRuns PoolRoLawsOrder)
open _root_.SSA.Ref (CRuleD16 PoolInnerLawsRuns PoolRoLawsTrees scRunsTotClSafety scTotCl)
open _root_.SSA.V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open _root_.SSA.Vaa55df56.Ref (PoolTotLaws satOrderIn_ofPool)
open _root_.SSA.Vf103e7f4.Ref (CTotEndsS poolLawRuns_forkFirst_endsS poolLawRuns_forkPast_endsS)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- A hereditarily valid local region supplies the triple required at parts with a start. -/
theorem scTotCl_local_endsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {d : CTm T Γ ξ l .reg}
    {F : CAssn T Γ} (hd : d.Local) (h : (scTotCl T).ValidReg L d F) : CTotEndsS d F :=
  Proofs.Ref.scTotCl_local_endsS hE hI hW1 hL hnb hd h

/-- Derive discard using the read-only tree law and both fork laws using fitting starts. -/
theorem poolTotLaws_totCl (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hRo : PoolRoLawsTrees T) :
    PoolTotLaws T 𝓔 (scTotCl T) :=
  Proofs.Ref.poolTotLaws_totCl hE hI hW1 hL hnb hRo

/-- Pool equality satisfies the laws with hereditary total premises at either flag. -/
theorem satOrderIn_totCl_ofPool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hThr : PoolThreadLawsRuns T 𝓔)
    (hRoO : PoolRoLawsOrder T 𝓔) (hRo : PoolRoLawsTrees T) (hIn : PoolInnerLawsRuns T Ax)
    (b : Bool) :
    SatOrderIn (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (scTotCl T) b :=
  satOrderIn_ofPool hE hI hW1 hL hThr hRoO (poolTotLaws_totCl hE hI hW1 hL hnb hRo) hIn b

end Ref
end SSA.Vf103e7f4
