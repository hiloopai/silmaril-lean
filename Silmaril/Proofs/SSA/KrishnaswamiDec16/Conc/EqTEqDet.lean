module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDet.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDet.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyRD16 T.parts Γ l}
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem proof_teqAt_det_totalD16 {P : CAssnD16 T Γ} {r r' : CTmD16 T Γ l .reg} {L₁ L₂ Lt : LTyRD16 T.parts Γ l}
    {δ δ' : Fx} (href : CRefRegD16 r r' P)
    (hnb : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegTD16 Lt r' P)
    (hv : CValidRegD16 L r P) (hv' : CValidRegD16 L r' P) : TEqAtD16 L r r' P := fun γ q hq D hD hqD => by
  have hE' := ModelD16.mt_equivariant (I := I) hE
  have hI' := ModelD16.mt_noInvent (I := I) hI hW1
  have s1 := (hv γ q hq D hD hqD).names hE hW1 hD hqD
  have s2 := (hv' γ q hq D hD hqD).names hE hW1 hD hqD
  have hc := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml)
    ((CTmD16.supports_den r γ).mono (Finset.coe_subset.2 hD))
  have hc' := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml)
    ((CTmD16.supports_den r' γ).mono (Finset.coe_subset.2 hD))
  exact Machine.TEqRev.of_agreeNom_cut hE' hI' hW1 (monotone_namesPostD16 _) monotone_const hqD s1 s2
    (Machine.RefNom.agreeNom_of_det_total hE' hI' hW1 (ModelD16.mt_persAct hL hW1) hc hc'
      (Machine.supp_fst_sub hqD) subset_rfl (href γ q hq D hD hqD)
      (Machine.PiSafeRev.unfold (hnb .nb hδ γ q hq D hD hqD)).seg
      (Machine.PiSafeRev.unfold (heff' .det hdet γ q hq D hD hqD)).seg
      (Machine.PiSafeRev.unfold (heff' .nb hnb' γ q hq D hD hqD)).seg
      (CValidRegTD16.not_diverges_cut hE hI hW1 htot hq hD hqD))

end Laws

end Ref

end SSA
