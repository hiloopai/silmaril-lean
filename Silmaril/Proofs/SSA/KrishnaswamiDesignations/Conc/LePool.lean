module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LePool.lean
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
  {L : LTyR T.parts Γ l} {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem proof_cValidReg_choice_iff :
    CValidReg L (CTm.choice r r') P ↔ CValidReg L r P ∧ CValidReg L r' P := by
  have key : ∀ γ (q : LPart 𝔸 W T.Fml) (D : Finset 𝔸), supp q.1 ⊆ D →
      (SafeAt L γ D ((CTm.choice r r').den γ) q ↔
        SafeAt L γ D (r.den γ) q ∧ SafeAt L γ D (r'.den γ) q) := by
    intro γ q D hqD
    rw [CTm.den_choice]
    refine I.flipS.safeD_choice_iff (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) ?_
    rw [← Prod.mk.eta (p := q.1), supp_prod] at hqD
    exact Finset.union_subset_left hqD
  exact ⟨fun h => ⟨fun γ q hq D hD hqD => ((key γ q D hqD).1 (h γ q hq D hD hqD)).1,
      fun γ q hq D hD hqD => ((key γ q D hqD).1 (h γ q hq D hD hqD)).2⟩,
    fun h γ q hq D hD hqD => (key γ q D hqD).2 ⟨h.1 γ q hq D hD hqD, h.2 γ q hq D hD hqD⟩⟩

theorem proof_poolEqAt_iff_le : PoolEqAt r r' P ↔ PoolLeAt r r' P ∧ PoolLeAt r' r P :=
  ⟨fun h => ⟨fun γ q hq D hD hqD => (h γ q hq D hD hqD).1,
      fun γ q hq D hD hqD => (h γ q hq D hD hqD).2⟩,
    fun h γ q hq D hD hqD => ⟨h.1 γ q hq D hD hqD, h.2 γ q hq D hD hqD⟩⟩

theorem _root_.SSA.Designated.SC.PoolLeAt.proof_trans (h : PoolLeAt r r' P) (h' : PoolLeAt r' r'' P) : PoolLeAt r r''
    P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).trans (h' γ q hq D hD hqD)

theorem _root_.SSA.Designated.SC.PoolLeAt.proof_le (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolLeAt r r' P)
    (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) : Pool.LeRev I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  ⟨safeD_univ (hv γ q hq D hD hqD), safeD_univ (hv' γ q hq D hD hqD), h γ q hq D hD hqD⟩

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1 in
theorem proof_poolLeAt_choice_left (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    PoolLeAt r (CTm.choice r r') P := fun γ q _ D hD _ =>
  Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
    (supports_denD r γ hD) (supports_denD (CTm.choice r r') γ hD)
    (refNom_cut_choice r r' γ D q.1.1)

include hE hI hW1 in
theorem proof_poolLeAt_choice_right (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    PoolLeAt r' (CTm.choice r r') P := fun γ q _ D hD _ =>
  Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
    (supports_denD r' γ hD) (supports_denD (CTm.choice r r') γ hD)
    (refNom_cut_choice' r r' γ D q.1.1)

variable (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem _root_.SSA.Designated.SC.PoolLeAt.proof_choice (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolLeAt r r' P) : PoolLeAt (CTm.choice r r') r' P := fun γ q hq D hD hqD => by
  have le := h.proof_le hv hv' γ q hq D hD hqD
  have b : Pool.LeRev I.Mt T.sem D ((CTm.choice r r').den γ) ((CTm.choice r' r').den γ) q.1 := by
    rw [CTm.den_choice, CTm.den_choice]
    refine Pool.LeSRev.bind_right hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (I.flipS.funSupports_pick (supports_denD r γ hD) (supports_denD r' γ hD))
      (I.flipS.funSupports_pick (supports_denD r' γ hD) (supports_denD r' γ hD)) subset_rfl
      (I.flipS.safeD_flip _ D q.1) fun D' z p' hD' _ hm => ?_
    obtain rfl : p' = q.1 := hm
    rcases I.flipS_cases z with rfl | rfl
    · rw [I.flipS.pick_l, I.flipS.pick_l]
      exact le.mono hD'
    · rw [I.flipS.pick_r, I.flipS.pick_r]
      exact Pool.LeSRev.refl
        (le.safe'.weaken hD' (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl)
  exact b.shows.trans ((AgreeAt.poolEqAt hE hI hW1 hL (agreeAt_choice_self r' P)
    (proof_cValidReg_choice_iff.2 ⟨hv', hv'⟩) hv') γ q hq D hD hqD).1

theorem proof_ceqReg_pool_le_iff :
    CEqReg (EqSem.pool T hE hI hW1 hL) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P := by
  rw [ceqReg_pool_iff, proof_poolEqAt_iff_le]
  constructor
  · rintro ⟨hc, hv', hle, -⟩
    exact ⟨(proof_cValidReg_choice_iff.1 hc).1, hv', (proof_poolLeAt_choice_left hE hI hW1 r r' P).proof_trans hle⟩
  · rintro ⟨hv, hv', hle⟩
    exact ⟨proof_cValidReg_choice_iff.2 ⟨hv, hv'⟩, hv', hle.proof_choice hE hI hW1 hL hv hv',
      proof_poolLeAt_choice_right hE hI hW1 r r' P⟩

end Laws

end Ref

end SSA.Designated
