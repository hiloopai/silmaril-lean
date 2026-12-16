module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDet.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqDet.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyR T.parts Γ l}
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem proof_teqAt_det_total {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {L₁ L₂ Lt : LTyR T.parts Γ l}
    {δ δ' : Fx} (href : CRefReg r r' P)
    (hnb : CEffReg (EffSem.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffReg (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegT Lt r' P)
    (hv : CValidReg L r P) (hv' : CValidReg L r' P) : TEqAt L r r' P := fun γ q hq D hD hqD => by
  have hE' := Model.mt_equivariant (I := I) hE
  have hI' := Model.mt_noInvent (I := I) hI hW1
  have s1 := (hv γ q hq D hD hqD).names hE hW1 hD hqD
  have s2 := (hv' γ q hq D hD hqD).names hE hW1 hD hqD
  have hc := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml)
    ((CTm.supports_den r γ).mono (Finset.coe_subset.2 hD))
  have hc' := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml)
    ((CTm.supports_den r' γ).mono (Finset.coe_subset.2 hD))
  exact Machine.TEqRev.of_agreeNom_cut hE' hI' hW1 (monotone_namesPost _) monotone_const hqD s1 s2
    (Machine.RefNom.agreeNom_of_det_total hE' hI' hW1 (Model.mt_persAct hL hW1) hc hc'
      (Machine.supp_fst_sub hqD) subset_rfl (href γ q hq D hD hqD)
      (Machine.PiSafeRev.unfold (hnb .nb hδ γ q hq D hD hqD)).seg
      (Machine.PiSafeRev.unfold (heff' .det hdet γ q hq D hD hqD)).seg
      (Machine.PiSafeRev.unfold (heff' .nb hnb' γ q hq D hD hqD)).seg
      (CValidRegT.not_diverges_cut hE hI hW1 htot hq hD hqD))

end Laws

end Ref

end SSA.Designated
