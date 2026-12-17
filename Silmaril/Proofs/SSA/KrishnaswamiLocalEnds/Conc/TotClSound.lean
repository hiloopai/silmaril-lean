module

public import Silmaril.SSA.KrishnaswamiLocalEnds.Thread.PoolLocalEnds.Thms
public import Silmaril.SSA.KrishnaswamiLocalEnds.Conc.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.TotClSound.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/TotClSound.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

namespace SSA.Vf103e7f4.Proofs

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

theorem scTotCl_local_endsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {d : CTm T Γ ξ l .reg}
    {F : CAssn T Γ} (hd : d.Local) (h : (scTotCl T).ValidReg L d F) : CTotEndsS d F :=
  fun γ q hq D hD hqD hst => by
    obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows (q : LPart 𝔸 W T.Fml).2
    exact ⟨T.lvl, _, _, m, O,
      Vf103e7f4.SC.Pool.TotCl.safeDTot_of_local hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
        (Model.mt_noInvent hI hW1) T.sem_smul (Model.mt_not_blocked hnb) T.lvl_smul m O hst
        (CTm.den_local_reg hL hW1 d hd γ) hqD (h γ q hq D hD hqD m O ha)⟩

theorem poolTotLaws_totCl (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hRo : PoolRoLawsTrees T) :
    PoolTotLaws T 𝓔 (scTotCl T) where
  discard {Γ ξ l L A P Q c ε₀} r hd hro hv hv' := fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_seq_wk] at s1 ⊢
    by_cases hs : Pool.HasStart I.sig (I.lab l) T.sem D q.1
    · obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows (q : LPart 𝔸 W T.Fml).2
      exact hRo.discard hqD ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
        (SSA.SC.Pool.TotCl.ends_of_ro hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
          (Model.mt_noInvent hI hW1) T.sem_smul hs.cast (hd.1 γ q hq D hD hqD m O ha)
          (hd.2 .ro (𝓔.has_fx.2 hro) γ q hq D hD hqD).2) s1 s2
    · exact ⟨Pool.LeR.of_not_hasStart hs s1.sup s2.sup, Pool.LeR.of_not_hasStart hs s2.sup s1.sup⟩
  forkFirst P Q := fun d r hc hΦ hent hct hv hv' =>
    poolLawRuns_forkFirst_endsS hE hI hW1 hL hnb P Q d r hc hΦ hent
      (scTotCl_local_endsS hE hI hW1 hL hnb hc hct.1) hv hv'
  forkPast P Q c := fun r hd hdt hv hv' =>
    poolLawRuns_forkPast_endsS hE hI hW1 hL hnb P Q c r hd
      (scTotCl_local_endsS hE hI hW1 hL hnb hd hdt.1) hv hv'

end Ref
end SSA.Vf103e7f4.Proofs
