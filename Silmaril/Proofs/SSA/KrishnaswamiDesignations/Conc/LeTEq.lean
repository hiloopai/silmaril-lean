module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LeTEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LeTEq.lean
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
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem _root_.SSA.Designated.SC.TEqAt.proof_segLeAt_of_le (h : TEqAt L (CTm.choice r r') r' P) : SegLeAt L r r' P :=
  fun γ q hq D hD hqD => by
    have ht := h γ q hq D hD hqD
    rw [CTm.den_choice] at ht
    exact I.flipS.relHalf_of_teq_choice ht

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem _root_.SSA.Designated.SC.SegLeAt.proof_teqAt_le (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : SegLeAt L r r' P) : TEqAt L (CTm.choice r r') r' P := fun γ q hq D hD hqD => by
  rw [CTm.den_choice]
  exact I.flipS.teq_choice_of_relHalf (Model.mt_noInvent hI hW1) hW1 (monotone_namesPost _)
    monotone_const hqD ((hv γ q hq D hD hqD).names hE hW1 hD hqD)
    ((hv' γ q hq D hD hqD).names hE hW1 hD hqD) (h γ q hq D hD hqD)

theorem proof_teqAt_iff_le :
    TEqAt L r r' P ↔ TEqAt L (CTm.choice r r') r' P ∧ TEqAt L (CTm.choice r' r) r P := by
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

theorem proof_teqAt_le_choice_left (hv : CValidReg L r P) (hv' : CValidReg L r' P) :
    TEqAt L (CTm.choice r (CTm.choice r r')) (CTm.choice r r') P := by
  refine SegLeAt.proof_teqAt_le hE hI hW1 hv (cValidReg_choice_iff.2 ⟨hv, hv'⟩)
    fun γ q hq D hD hqD => ?_
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTm.supports_den (CTm.choice r r') γ)
  rw [CTm.cut_den_choice] at hsup ⊢
  refine Machine.RelHalf.of_step_right
    (c₁' := Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) I.flipS.l))
    (fun g w _ => Model.step_choice _ hsup (Or.inl rfl) w) ?_
  rw [I.flipS.pick_l]
  exact (Machine.TEqRev.refl (Model.mt_noInvent hI hW1) hW1 (monotone_namesPost _) monotone_const
    hqD ((hv γ q hq D hD hqD).names hE hW1 hD hqD)).unfold.seg.left

theorem proof_teqAt_le_choice_right (hv : CValidReg L r P) (hv' : CValidReg L r' P) :
    TEqAt L (CTm.choice r' (CTm.choice r r')) (CTm.choice r r') P := by
  refine SegLeAt.proof_teqAt_le hE hI hW1 hv' (cValidReg_choice_iff.2 ⟨hv, hv'⟩)
    fun γ q hq D hD hqD => ?_
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTm.supports_den (CTm.choice r r') γ)
  rw [CTm.cut_den_choice] at hsup ⊢
  refine Machine.RelHalf.of_step_right
    (c₁' := Tree.cut (I.flipS.pick (r.den γ) (r'.den γ) I.flipS.r))
    (fun g w _ => Model.step_choice _ hsup (Or.inr rfl) w) ?_
  rw [I.flipS.pick_r]
  exact (Machine.TEqRev.refl (Model.mt_noInvent hI hW1) hW1 (monotone_namesPost _) monotone_const
    hqD ((hv' γ q hq D hD hqD).names hE hW1 hD hqD)).unfold.seg.left

end Laws

section Newlock

variable {R : FmlIn T Γ} {a a' b : CTm T (.base T.lck :: Γ) ξ.c l .reg}

theorem _root_.SSA.Designated.SC.TEqAt.proof_of_le_newlock
    (h : TEqAt L (CTm.choice (.newlock R a) (.newlock R a')) (.newlock R a') P) (γ : I.env Γ)
    (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {ℓ : 𝔸} {pR p₀ p' : Part 𝔸 W T.Fml} (hpR : pR ∈ T.sem (R.at γ))
    (hj : Join pR p₀ q.1) (hℓ : ℓ ∉ D)
    (hj' : Join p₀ (cell W ℓ (LCell.full false (R.at γ))) p') :
    I.Mt.TEqRev T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) (insert ℓ D)
      (a.den (γ, T.lckN.of ℓ)) (a'.den (γ, T.lckN.of ℓ)) p' := by
  have ht := h γ q hq D hD hqD
  rw [CTm.den_choice, CTm.den_newlock, CTm.den_newlock] at ht
  exact I.flipS.teq_of_teq_choice_thr ht (r := ℓ) (m := .main) (G' := insert ℓ D) (p' := p')
    ⟨pR, p₀, hpR, hj, hℓ, hj', rfl, rfl⟩

theorem proof_not_teqAt_le_newlock (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ)
    (hR : emp ∈ T.sem (R.at γ))
    (hab : ∀ ℓ : 𝔸, ∃ x y : I.lab l, x ≠ y ∧ a.den (γ, T.lckN.of ℓ) = Tree.ret x ∧
      b.den (γ, T.lckN.of ℓ) = Tree.ret y) :
    ¬ TEqAt L (CTm.choice (.newlock R a) (.newlock R (CTm.choice a b)))
      (.newlock R (CTm.choice a b)) P := by
  intro h
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (supp γ ∪ supp q.1 ∪ q.1.2.2.1.dom)
  simp only [Finset.mem_union, not_or] at hℓ
  obtain ⟨x, y, hxy, ea, eb⟩ := hab ℓ
  have ht := h.proof_of_le_newlock γ q hq (supp γ ∪ supp q.1) Finset.subset_union_left
    Finset.subset_union_right hR (join_comm (join_emp q.1))
    (by simp only [Finset.mem_union, not_or]; exact hℓ.1)
    (join_cell_of_not_mem (LCell.full false (R.at γ)) hℓ.2)
  rw [CTm.den_choice, ea, eb] at ht
  exact I.flipS.not_teq_ret_choice hxy ht

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem proof_poolLeAt_newlock_choice (hv : CValidReg L (.newlock R a) P)
    (hv' : CValidReg L (.newlock R (CTm.choice a b)) P) :
    PoolLeAt (.newlock R a) (.newlock R (CTm.choice a b)) P := fun γ q hq D hD hqD => by
  have s := safeD_univ (hv γ q hq D hD hqD)
  have s' := safeD_univ (hv' γ q hq D hD hqD)
  rw [CTm.den_newlock] at s s' ⊢
  rw [CTm.den_newlock]
  refine (Pool.LeSRev.thr hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ => subset_rfl) s s'
    fun ℓ m G' p' hg => ?_).shows
  have g := (s.unfold.gives hW1 hqD hg).1
  have g' := (s'.unfold.gives hW1 hqD hg).1
  exact ⟨g.conseq (fun _ _ _ => trivial) fun _ => subset_rfl,
    g'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl,
    Pool.ShowsLeS.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
      g.supports g'.supports (refNom_cut_choice a b _ G' p'.1)⟩

end Newlock

end Ref

end SSA.Designated
