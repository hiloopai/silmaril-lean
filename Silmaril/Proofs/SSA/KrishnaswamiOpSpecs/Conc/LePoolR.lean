module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LePoolR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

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
  {L : LTyR T.parts Γ l} {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅)

include hE hI hW1 hnb in
theorem proof_poolLeAtR_choice_left (hv : CValidReg L r P) (r' : CTm T Γ ξ l .reg) :
    PoolLeAtR r (CTm.choice r r') P := fun γ q hq D hD hqD =>
  ⟨Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
      (supports_denD r γ hD) (supports_denD (CTm.choice r r') γ hD)
      (refNom_cut_choice r r' γ D q.1.1),
    Pool.ShowsStuckS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
      (Model.mt_not_blocked hnb) (cValidReg_validRuns hv γ q hq D hD hqD)
      (supports_denD (CTm.choice r r') γ hD) (refNom_cut_choice r r' γ D q.1.1)⟩

include hE hI hW1 hnb in
theorem proof_poolLeAtR_choice_right (r : CTm T Γ ξ l .reg) (hv' : CValidReg L r' P) :
    PoolLeAtR r' (CTm.choice r r') P := fun γ q hq D hD hqD =>
  ⟨Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
      (supports_denD r' γ hD) (supports_denD (CTm.choice r r') γ hD)
      (refNom_cut_choice' r r' γ D q.1.1),
    Pool.ShowsStuckS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
      (Model.mt_not_blocked hnb) (cValidReg_validRuns hv' γ q hq D hD hqD)
      (supports_denD (CTm.choice r r') γ hD) (refNom_cut_choice' r r' γ D q.1.1)⟩

variable (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hnb hL

theorem _root_.SSA.Designated.SC.AgreeAt.proof_poolEqAtR {s s' : CTm T Γ ξ l .reg} (h : AgreeAt s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAtR s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have s1 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s.den γ) q.1 :=
    safeD_univ (hv γ q hq D hD hqD)
  have s2 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s'.den γ) q.1 :=
    safeD_univ (hv' γ q hq D hD hqD)
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have t1 := Machine.SafeDRev.thrF_of_bind ha s1
  have t2 := Machine.SafeDRev.thrF_of_bind ha' s2
  have eq := Pool.EquivRet.of_agreeNom hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    T.sem_smul (Model.mt_not_blocked hnb) hqD ha ha' t1 t2 (hag t1 t2)
  have v1 := s1.validRuns (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl
  have v2 := s2.validRuns (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl
  have r1 := Pool.LeRet.bind_left hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hk (Finset.Subset.refl D) eq.1 v1 v2
  have r2 := Pool.LeRet.bind_left hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hk (Finset.Subset.refl D) eq.2 v2 v1
  exact ⟨⟨r1.shows, r1.stuck⟩, ⟨r2.shows, r2.stuck⟩⟩

theorem _root_.SSA.Designated.SC.PoolLeAtR.proof_choice (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolLeAtR r r' P) : PoolLeAtR (CTm.choice r r') r' P := fun γ q hq D hD hqD => by
  have le := h.leR hv hv' γ q hq D hD hqD
  have b : Pool.LeRet I.Mt T.sem D ((CTm.choice r r').den γ) ((CTm.choice r' r').den γ) q.1 := by
    rw [CTm.den_choice, CTm.den_choice]
    refine Pool.LeR.bind_right hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (I.flipS.funSupports_pick (supports_denD r γ hD) (supports_denD r' γ hD))
      (I.flipS.funSupports_pick (supports_denD r' γ hD) (supports_denD r' γ hD)) subset_rfl
      (I.flipS.safeD_flip _ D q.1) fun D' z p' hD' _ hm => ?_
    obtain rfl : p' = q.1 := hm
    rcases I.flipS_cases z with rfl | rfl
    · rw [I.flipS.pick_l, I.flipS.pick_l]
      exact le.mono hD'
    · rw [I.flipS.pick_r, I.flipS.pick_r]
      exact (Pool.LeR.refl (cValidReg_validRuns hv' γ q hq D hD hqD)).mono hD'
  have e := (AgreeAt.proof_poolEqAtR hE hI hW1 hnb hL (agreeAt_choice_self r' P)
    (cValidReg_choice_iff.2 ⟨hv', hv'⟩) hv') γ q hq D hD hqD
  exact ⟨b.shows.trans e.1.1, b.stuck.trans e.1.2⟩

theorem proof_ceqReg_poolR_le_iff :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAtR r r' P := by
  rw [ceqReg_poolR_iff, poolEqAtR_iff_le]
  constructor
  · rintro ⟨hc, hv', hle, -⟩
    exact ⟨(cValidReg_choice_iff.1 hc).1, hv',
      (proof_poolLeAtR_choice_left hE hI hW1 hnb (cValidReg_choice_iff.1 hc).1 r').trans hle⟩
  · rintro ⟨hv, hv', hle⟩
    exact ⟨cValidReg_choice_iff.2 ⟨hv, hv'⟩, hv', hle.proof_choice hE hI hW1 hnb hL hv hv',
      proof_poolLeAtR_choice_right hE hI hW1 hnb r hv'⟩

theorem proof_ceqReg_poolR_le_iff' :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧
        ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
          Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 := by
  rw [proof_ceqReg_poolR_le_iff hE hI hW1 hnb hL]
  exact ⟨fun ⟨hv, hv', h⟩ => ⟨hv, hv', h.leR hv hv'⟩,
    fun ⟨hv, hv', h⟩ => ⟨hv, hv', fun γ q hq D hD hqD =>
      ⟨(h γ q hq D hD hqD).shows, (h γ q hq D hD hqD).stuck⟩⟩⟩

theorem proof_ceqReg_poolR_iff_le :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L r r' P ↔
      CEqReg (EqSem.poolR T hE hI hW1 hL) L (CTm.choice r r') r' P ∧
        CEqReg (EqSem.poolR T hE hI hW1 hL) L (CTm.choice r' r) r P := by
  rw [ceqReg_poolR_iff, proof_ceqReg_poolR_le_iff hE hI hW1 hnb hL,
    proof_ceqReg_poolR_le_iff hE hI hW1 hnb hL, poolEqAtR_iff_le]
  exact ⟨fun ⟨hv, hv', h, h'⟩ => ⟨⟨hv, hv', h⟩, hv', hv, h'⟩,
    fun ⟨⟨hv, hv', h⟩, _, _, h'⟩ => ⟨hv, hv', h, h'⟩⟩

end Laws

end Ref

end SSA.Designated
