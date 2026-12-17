module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClSafety.Defs

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotClSafety.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

theorem proof_scTotCl_validReg_cl {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : (scTot T).ValidReg L r P) : (scTotCl T).ValidReg L r P :=
  fun γ => scTot_validAt_cl (s := supp γ) (h γ)

theorem proof_scTotCl_validLab_cl {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (scTot T).ValidLab L t M) : (scTotCl T).ValidLab L t M :=
  fun γ e => scTot_validAt_cl (s := supp γ ∪ supp e) (h γ e)

theorem _root_.SSA.V5f8fd950.SC.CEqRegRuns.proof_totCl (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L L' : LTyR T.parts Γ l}
    {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg}
    (h : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P)
    (hv : (scTotCl T).ValidReg L' r' P) : (scTotCl T).ValidReg L' r P :=
  SafeRel.ValidReg.sub_le (scTotCl_sub_leRet hW1)
    (fun γ q hq D hD hK => (((ceqRegRuns_pool_iff hE hI hW1 hL).1 h).2.2 γ q hq D hD hK).1) hv

end SSA.V5f8fd950.Ref
