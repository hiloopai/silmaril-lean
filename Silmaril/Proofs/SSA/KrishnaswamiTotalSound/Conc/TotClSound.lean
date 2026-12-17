module

public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.TotClSound.Defs
public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClSafety.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.DetThruAll.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/TotClSound.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

namespace SSA.Vaa55df56.Proofs

open _root_.SSA.Designated
open _root_.SSA.Designated.Ref hiding CJudg CEffAlg CLaw
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref (CJudg CEffAlg PoolThreadLawsRuns PoolRoLawsOrder)
open _root_.SSA.Ref (CRuleD16 PoolInnerLawsRuns PoolRoLawsTrees scRunsTotClSafety scTotCl)
open _root_.SSA.V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

open SSA.Vaa55df56.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem scRunsTotClSafety_toRunsPart (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    V8360033b.Ref.Safety.Moded.ToRunsPart (scRunsTotClSafety hE hI hW1 hL hSg) 𝓔 := by
  intro j hj
  cases j with
  | reg μ L r P ε => cases μ <;> exact hj
  | lab μ L t M => cases μ <;> exact hj
  | eqReg b L r r' P => exact hj
  | eqLab b L t t' M => exact hj

theorem CDerOn.soundIn_totCl (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : Va743ddf4.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemIn (scRunsTotClSafety hE hI hW1 hL hSg) E :=
  V8360033b.Ref.CDerOn.soundIn (scRunsTotClSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg h𝓔 hnb
    hLaw hLe hDet hU hUN (fun _ _ => V4b3f8f5b.Ref.scRuns_roInvAtR hW1)
    (scRunsTotClSafety_toRunsPart hE hI hW1 hL hSg) h

theorem _root_.SSA.Vaa55df56.Proofs.SC.EqSemRuns.pool_detSoundOrderIn_totCl
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    DetSoundOrderIn (EqSemRuns.pool T hE hI hW1 hL) (scTotCl T) := by
  intro Γ ξ l L P r r' δ δ' hv _ _ ht he' hdet _ heq γ q hq D hD hqD
  obtain ⟨-, hvr', hle, -⟩ := heq γ q hq D hD hqD
  have hvr := scRuns_validReg.1 hv γ q hq D hD hqD
  have hvr1 : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) q.1 :=
    Pool.ValidRuns.conseq hvr (fun _ _ _ => trivial) fun _ => subset_rfl
  have h1 : Pool.LeRet I.Mt T.sem D (r.den γ) ((CTm.choice r r').den γ) q.1 :=
    ⟨hvr1, hle.valid,
      Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
        (supports_denD r γ hD) (supports_denD (CTm.choice r r') γ hD)
        (refNom_cut_choice r r' γ D q.1.1),
      Pool.ShowsStuckS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
        (Model.mt_not_blocked hnb) hvr1 (supports_denD (CTm.choice r r') γ hD)
        (refNom_cut_choice r r' γ D q.1.1)⟩
  have h2 : Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 := h1.trans hle
  obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows (q : LPart 𝔸 W T.Fml).2
  have hSp : ∀ o : Option T.Fml, Pool.StopOk T.sem (fun D' => {p | ∃ O',
      p ∈ (fun (_ : Finset ℕ) (_ : Finset 𝔸) => (∅ : Set (Part 𝔸 W T.Fml))) O' D'}) o := fun o =>
    Pool.StopOk.anti (fun _ p hp => by obtain ⟨_, hp⟩ := hp; exact hp) (Pool.stopOk_empty o)
  have h3 : Pool.LeRet I.Mt T.sem D (r'.den γ) (r.den γ) q.1 :=
    Vaa55df56.SC.Pool.detConvStart hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (fun a => Model.mt_localAct hL hW1 a) (Model.mt_not_blocked hnb) T.sem_smul hqD h2
      (he' .det hdet γ q hq D hD hqD).2 fun E _ D₁ Tb t o q' hDD hK hF hd =>
        (ht γ q hq D hD hqD m O ha).not_divAt hW1 (Model.mt_persAct hL hW1)
          (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul hDD hK (hSp o) hF q'
          ⟨D₁, _, Relation.ReflTransGen.refl, hd⟩
  exact ⟨Pool.ValidRuns.names hW1 hvr, hvr', h2, h3⟩

theorem poolTotLaws_totCl (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hRo : PoolRoLawsTrees T)
    (hLoc : TotClLocalEnds T) : PoolTotLaws T 𝓔 (scTotCl T) where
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
    poolLawRuns_forkFirst_ends hE hI hW1 hL hnb P Q d r hc hΦ hent (hLoc hc hct.1) hv hv'
  forkPast P Q c := fun r hd hdt hv hv' =>
    poolLawRuns_forkPast_ends hE hI hW1 hL hnb P Q c r hd (hLoc hd hdt.1) hv hv'

end Ref
end SSA.Vaa55df56.Proofs
