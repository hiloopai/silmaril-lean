module

public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Defs
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolLocalEnds.Thms
public import Silmaril.SSA.KrishnaswamiLocalEnds.Conc.TotClSound.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/TotClSound.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded SC guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-sc.md).

Re-establish the pool laws on the guarded domain. The reverse order
uses nondivergence at fitting starts. Local triples there suffice for
both fork laws.
-/

public section

namespace SSA.V933cfb5a.Proofs

open Designated
open Designated.Ref hiding CJudg CEffAlg CLaw
open Designated.SC
open Vff77e904.Ref (PoolThreadLawsRuns PoolRoLawsOrder)
open SSA.Ref (CRuleD16 PoolInnerLawsRuns PoolRoLawsTrees)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open Vaa55df56.Ref (PoolTotLaws satOrderIn_ofPool)
open Vf103e7f4.Ref (CTotEndsS poolLawRuns_forkFirst_endsS poolLawRuns_forkPast_endsS)
open Nom SepAlg
open scoped Pointwise ProdAlg

open SSA.V933cfb5a.Ref

namespace Ref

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

theorem _root_.SSA.V933cfb5a.Proofs.SC.EqSemRuns.pool_detSoundOrderIn_totCl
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

theorem scTotCl_local_endsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {d : CTm T Γ ξ l .reg}
    {F : CAssn T Γ} (hd : d.Local) (h : (scTotCl T).ValidReg L d F) : CTotEndsS d F :=
  fun γ q hq D hD hqD hst => by
    obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows (q : LPart 𝔸 W T.Fml).2
    exact ⟨T.lvl, _, _, m, O,
      V5f8fd950.SC.Pool.TotCl.safeDTot_of_local hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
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
        (V5f8fd950.SC.Pool.TotCl.ends_of_ro hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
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
end SSA.V933cfb5a.Proofs
