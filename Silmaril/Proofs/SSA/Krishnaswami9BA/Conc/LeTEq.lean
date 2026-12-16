module

public import Silmaril.SSA.Krishnaswami9BA.Conc.LeTEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LeTEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

theorem TEqAt9BA.proof_segLeAt_of_le (h : TEqAt9BA L (CTm9BA.choice r r') r' P) : SegLeAt L r r' P :=
  fun γ q hq D hD hqD => by
    have ht := h γ q hq D hD hqD
    rw [CTm9BA.den_choice] at ht
    exact I.flipS.relHalf_of_teq_choice ht

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem SegLeAt.proof_teqAt_le (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P)
    (h : SegLeAt L r r' P) : TEqAt9BA L (CTm9BA.choice r r') r' P := fun γ q hq D hD hqD => by
  rw [CTm9BA.den_choice]
  exact I.flipS.teq_choice_of_relHalf (ModelD16.mt_noInvent hI hW1) hW1 (monotone_namesPostD16 _)
    monotone_const hqD ((hv γ q hq D hD hqD).names hE hW1 hD hqD)
    ((hv' γ q hq D hD hqD).names hE hW1 hD hqD) (h γ q hq D hD hqD)

theorem proof_teqAt_iff_le :
    TEqAt9BA L r r' P ↔ TEqAt9BA L (CTm9BA.choice r r') r' P ∧ TEqAt9BA L (CTm9BA.choice r' r) r P := by
  constructor
  · intro h
    exact ⟨h.segLeAt.proof_teqAt_le hE hI hW1 h.valid_left h.valid_right,
      h.symm.segLeAt.proof_teqAt_le hE hI hW1 h.valid_right h.valid_left⟩
  · rintro ⟨h, h'⟩ γ q hq D hD hqD
    have hv := (cValidReg_choice_iff.1 h.valid_left).1
    refine Machine.TEqRev.fold ⟨hqD, (hv γ q hq D hD hqD).names hE hW1 hD hqD,
      (h.valid_right γ q hq D hD hqD).names hE hW1 hD hqD, h.proof_segLeAt_of_le γ q hq D hD hqD,
      (h'.proof_segLeAt_of_le γ q hq D hD hqD).mono subset_rfl fun G x' x h₁ he => ?_⟩
    exact (EndRel.symm he).mono fun _ _ _ _ _ _ ht => ht.symm

theorem proof_teqAt_le_choice_left (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P) :
    TEqAt9BA L (CTm9BA.choice r (CTm9BA.choice r r')) (CTm9BA.choice r r') P := by
  refine SegLeAt.proof_teqAt_le hE hI hW1 hv (cValidReg_choice_iff.2 ⟨hv, hv'⟩)
    fun γ q hq D hD hqD => ?_
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTm9BA.supports_den (CTm9BA.choice r r') γ)
  rw [CTm9BA.cut_den_choice] at hsup ⊢
  refine Machine.RelHalf.of_step_right
    (c₁' := Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) I.flipS.l))
    (fun g w _ => ModelD16.step_choice _ hsup (Or.inl rfl) w) ?_
  rw [I.flipS.pick_l]
  exact (Machine.TEqRev.refl (ModelD16.mt_noInvent hI hW1) hW1 (monotone_namesPostD16 _) monotone_const
    hqD ((hv γ q hq D hD hqD).names hE hW1 hD hqD)).unfold.seg.left

theorem proof_teqAt_le_choice_right (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P) :
    TEqAt9BA L (CTm9BA.choice r' (CTm9BA.choice r r')) (CTm9BA.choice r r') P := by
  refine SegLeAt.proof_teqAt_le hE hI hW1 hv' (cValidReg_choice_iff.2 ⟨hv, hv'⟩)
    fun γ q hq D hD hqD => ?_
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTm9BA.supports_den (CTm9BA.choice r r') γ)
  rw [CTm9BA.cut_den_choice] at hsup ⊢
  refine Machine.RelHalf.of_step_right
    (c₁' := Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) I.flipS.r))
    (fun g w _ => ModelD16.step_choice _ hsup (Or.inr rfl) w) ?_
  rw [I.flipS.pick_r]
  exact (Machine.TEqRev.refl (ModelD16.mt_noInvent hI hW1) hW1 (monotone_namesPostD16 _) monotone_const
    hqD ((hv' γ q hq D hD hqD).names hE hW1 hD hqD)).unfold.seg.left

end Laws

section Newlock

variable {R : FmlInD16 T Γ} {a a' b : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg}

theorem TEqAt9BA.proof_of_le_newlock
    (h : TEqAt9BA L (CTm9BA.choice (.newlock R a) (.newlock R a')) (.newlock R a') P) (γ : I.env Γ)
    (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {ℓ : 𝔸} {pR p₀ p' : Part 𝔸 W T.Fml} (hpR : pR ∈ T.sem (R.at γ))
    (hj : Join pR p₀ q.1) (hℓ : ℓ ∉ D)
    (hj' : Join p₀ (cell W ℓ (LCell.full false (R.at γ))) p') :
    I.Mt.TEqRev T.sem (Machine.namesPost (postDD16 L γ q.2)) (fun _ => ∅) (insert ℓ D)
      (a.den (γ, T.lckN.of ℓ)) (a'.den (γ, T.lckN.of ℓ)) p' := by
  have ht := h γ q hq D hD hqD
  rw [CTm9BA.den_choice, CTm9BA.den_newlock, CTm9BA.den_newlock] at ht
  exact I.flipS.teq_of_teq_choice_thr ht (r := ℓ) (m := .main) (G' := insert ℓ D) (p' := p')
    ⟨pR, p₀, hpR, hj, hℓ, hj', rfl, rfl⟩

theorem proof_not_teqAt_le_newlock (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ)
    (hR : emp ∈ T.sem (R.at γ))
    (hab : ∀ ℓ : 𝔸, ∃ x y : I.lab l, x ≠ y ∧ a.den (γ, T.lckN.of ℓ) = Tree.ret x ∧
      b.den (γ, T.lckN.of ℓ) = Tree.ret y) :
    ¬ TEqAt9BA L (CTm9BA.choice (.newlock R a) (.newlock R (CTm9BA.choice a b)))
      (.newlock R (CTm9BA.choice a b)) P := by
  intro h
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (supp γ ∪ supp q.1 ∪ q.1.2.2.1.dom)
  simp only [Finset.mem_union, not_or] at hℓ
  obtain ⟨x, y, hxy, ea, eb⟩ := hab ℓ
  have ht := h.proof_of_le_newlock γ q hq (supp γ ∪ supp q.1) Finset.subset_union_left
    Finset.subset_union_right hR (join_comm (join_emp q.1))
    (by simp only [Finset.mem_union, not_or]; exact hℓ.1)
    (join_cell_of_not_mem (LCell.full false (R.at γ)) hℓ.2)
  rw [CTm9BA.den_choice, ea, eb] at ht
  exact I.flipS.not_teq_ret_choice hxy ht

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem proof_poolLeAt_newlock_choice (hv : CValidReg9BA L (.newlock R a) P)
    (hv' : CValidReg9BA L (.newlock R (CTm9BA.choice a b)) P) :
    PoolLeAt (.newlock R a) (.newlock R (CTm9BA.choice a b)) P := fun γ q hq D hD hqD => by
  have s := safeD_univD16 (hv γ q hq D hD hqD)
  have s' := safeD_univD16 (hv' γ q hq D hD hqD)
  rw [CTm9BA.den_newlock] at s s' ⊢
  rw [CTm9BA.den_newlock]
  refine (Pool.LeSRev.thr hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
    (ModelD16.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ => subset_rfl) s s'
    fun ℓ m G' p' hg => ?_).shows
  have g := (s.unfold.gives hW1 hqD hg).1
  have g' := (s'.unfold.gives hW1 hqD hg).1
  exact ⟨g.conseq (fun _ _ _ => trivial) fun _ => subset_rfl,
    g'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl,
    Pool.ShowsLeS.of_cut hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) T.sem_smul
      g.supports g'.supports (refNom_cut_choice9BA a b _ G' p'.1)⟩

end Newlock

end Ref

end SSA
