module

public import Silmaril.SSA.Krishnaswami9BA.Conc.LePool.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LePool.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l} {r r' r'' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

theorem proof_cValidReg_choice_iff :
    CValidReg9BA L (CTm9BA.choice r r') P ↔ CValidReg9BA L r P ∧ CValidReg9BA L r' P := by
  have key : ∀ γ (q : LPart 𝔸 W T.Fml) (D : Finset 𝔸), supp q.1 ⊆ D →
      (SafeAtD16 L γ D ((CTm9BA.choice r r').den γ) q ↔
        SafeAtD16 L γ D (r.den γ) q ∧ SafeAtD16 L γ D (r'.den γ) q) := by
    intro γ q D hqD
    rw [CTm9BA.den_choice]
    refine I.flipS.safeD_choice_iff (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) ?_
    rw [← Prod.mk.eta (p := q.1), supp_prod] at hqD
    exact Finset.union_subset_left hqD
  exact ⟨fun h => ⟨fun γ q hq D hD hqD => ((key γ q D hqD).1 (h γ q hq D hD hqD)).1,
      fun γ q hq D hD hqD => ((key γ q D hqD).1 (h γ q hq D hD hqD)).2⟩,
    fun h γ q hq D hD hqD => (key γ q D hqD).2 ⟨h.1 γ q hq D hD hqD, h.2 γ q hq D hD hqD⟩⟩

theorem proof_poolEqAt_iff_le : PoolEqAt9BA r r' P ↔ PoolLeAt r r' P ∧ PoolLeAt r' r P :=
  ⟨fun h => ⟨fun γ q hq D hD hqD => (h γ q hq D hD hqD).1,
      fun γ q hq D hD hqD => (h γ q hq D hD hqD).2⟩,
    fun h γ q hq D hD hqD => ⟨h.1 γ q hq D hD hqD, h.2 γ q hq D hD hqD⟩⟩

theorem PoolLeAt.proof_trans (h : PoolLeAt r r' P) (h' : PoolLeAt r' r'' P) : PoolLeAt r r'' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).trans (h' γ q hq D hD hqD)

theorem PoolLeAt.proof_le (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P) (h : PoolLeAt r r' P)
    (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) : Pool.LeRev I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  ⟨safeD_univD16 (hv γ q hq D hD hqD), safeD_univD16 (hv' γ q hq D hD hqD), h γ q hq D hD hqD⟩

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1 in
theorem proof_poolLeAt_choice_left (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    PoolLeAt r (CTm9BA.choice r r') P := fun γ q _ D hD _ =>
  Pool.ShowsLeS.of_cut hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) T.sem_smul
    (supports_denD9BA r γ hD) (supports_denD9BA (CTm9BA.choice r r') γ hD)
    (refNom_cut_choice9BA r r' γ D q.1.1)

include hE hI hW1 in
theorem proof_poolLeAt_choice_right (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    PoolLeAt r' (CTm9BA.choice r r') P := fun γ q _ D hD _ =>
  Pool.ShowsLeS.of_cut hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) T.sem_smul
    (supports_denD9BA r' γ hD) (supports_denD9BA (CTm9BA.choice r r') γ hD)
    (refNom_cut_choice'9BA r r' γ D q.1.1)

variable (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem PoolLeAt.proof_choice (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P)
    (h : PoolLeAt r r' P) : PoolLeAt (CTm9BA.choice r r') r' P := fun γ q hq D hD hqD => by
  have le := h.proof_le hv hv' γ q hq D hD hqD
  have b : Pool.LeRev I.Mt T.sem D ((CTm9BA.choice r r').den γ) ((CTm9BA.choice r' r').den γ) q.1 := by
    rw [CTm9BA.den_choice, CTm9BA.den_choice]
    refine Pool.LeSRev.bind_right hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
      (ModelD16.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (I.flipS.funSupports_pick (supports_denD9BA r γ hD) (supports_denD9BA r' γ hD))
      (I.flipS.funSupports_pick (supports_denD9BA r' γ hD) (supports_denD9BA r' γ hD)) subset_rfl
      (I.flipS.safeD_flip _ D q.1) fun D' z p' hD' _ hm => ?_
    obtain rfl : p' = q.1 := hm
    rcases I.flipS_cases z with rfl | rfl
    · rw [I.flipS.pick_l, I.flipS.pick_l]
      exact le.mono hD'
    · rw [I.flipS.pick_r, I.flipS.pick_r]
      exact Pool.LeSRev.refl
        (le.safe'.weaken hD' (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl)
  exact b.shows.trans ((AgreeAt9BA.poolEqAt hE hI hW1 hL (agreeAt_choice_self9BA r' P)
    (proof_cValidReg_choice_iff.2 ⟨hv', hv'⟩) hv') γ q hq D hD hqD).1

theorem proof_ceqReg_pool_le_iff :
    CEqReg9BA (EqSemD16.pool T hE hI hW1 hL) L (CTm9BA.choice r r') r' P ↔
      CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolLeAt r r' P := by
  rw [ceqReg_pool_iff9BA, proof_poolEqAt_iff_le]
  constructor
  · rintro ⟨hc, hv', hle, -⟩
    exact ⟨(proof_cValidReg_choice_iff.1 hc).1, hv', (proof_poolLeAt_choice_left hE hI hW1 r r' P).proof_trans hle⟩
  · rintro ⟨hv, hv', hle⟩
    exact ⟨proof_cValidReg_choice_iff.2 ⟨hv, hv'⟩, hv', hle.proof_choice hE hI hW1 hL hv hv',
      proof_poolLeAt_choice_right hE hI hW1 r r' P⟩

end Laws

end Ref

end SSA
