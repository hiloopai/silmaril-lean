module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDet.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqAt.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqAgreeCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDet.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyR T.parts Γ l}
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem proof_teqAt_det_totalRev {P : CAssn T Γ} {r r' : CTm T Γ l .reg} {L₁ L₂ Lt : LTyR T.parts Γ l}
    {δ δ' : Fx} (href : CRefReg r r' P)
    (hnb : CEffRegRev (EffSem.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffRegRev (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegTRev Lt r' P)
    (hv : CValidRegRev L r P) (hv' : CValidRegRev L r' P) : TEqAtRev L r r' P := fun γ q hq D hD hqD => by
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
      (CValidRegTRev.not_diverges_cut hE hI hW1 htot hq hD hqD))

end Laws

end Ref

end SSA
