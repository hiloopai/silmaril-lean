module

public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClSafety.Defs
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Conc.TotBelowLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/TotClSafety.lean
   Revision 591017e03a909f2d0ec8b767a7da46ed71f07c9d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-- Threadwise total validity of a region implies hereditary validity. -/
theorem _root_.SSA.Ref.scTotCl_validReg_cl {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : (scTot T).ValidReg L r P) : (scTotCl T).ValidReg L r P :=
  fun γ => scTot_validAt_cl (s := supp γ) (h γ)

/-- The same inclusion for labels reserves the argument support. -/
theorem _root_.SSA.Ref.scTotCl_validLab_cl {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (scTot T).ValidLab L t M) : (scTotCl T).ValidLab L t M :=
  fun γ e => scTot_validAt_cl (s := supp γ ∪ supp e) (h γ e)

/-- Transport hereditary validity from right to left. The two stoup types may differ. -/
theorem _root_.SSA.SC.CEqRegRuns.totCl (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L L' : LTyR T.parts Γ l}
    {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg}
    (h : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P)
    (hv : (scTotCl T).ValidReg L' r' P) : (scTotCl T).ValidReg L' r P :=
  SafeRel.ValidReg.sub_le (scTotCl_sub_leRet hW1)
    (fun γ q hq D hD hK => (((ceqRegRuns_pool_iff hE hI hW1 hL).1 h).2.2 γ q hq D hD hK).1) hv

end SSA.Designated.Ref
