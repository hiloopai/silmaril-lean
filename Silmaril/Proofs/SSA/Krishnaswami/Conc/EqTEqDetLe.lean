module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDetLe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDetLe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

theorem CTm.proof_den_choice (r r' : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.choice r r').den γ =
      Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.inhale (.sum .unit .unit) (choiceFam I γ)))
        (pick (r.den γ) (r'.den γ)) := by
  rw [CTm.choice, den_inhale]
  congr 1
  funext b
  rcases b with u | u
  · show (CTm.case (.var .z) r.wk.wk r'.wk.wk).den ((γ, Sum.inl u) : I.env (_ :: Γ)) = _
    simp only [CTm.den, Model.val]
    exact (CTm.den_wk _ _ _).trans (CTm.den_wk _ _ _)
  · show (CTm.case (.var .z) r.wk.wk r'.wk.wk).den ((γ, Sum.inr u) : I.env (_ :: Γ)) = _
    simp only [CTm.den, Model.val]
    exact (CTm.den_wk _ _ _).trans (CTm.den_wk _ _ _)

theorem CTm.proof_cut_den_choice (r r' : CTm T Γ l .reg) (γ : I.env Γ) :
    Tree.cut ((CTm.choice r r').den γ) =
      Tree.node (R := I.sig.R) (inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ))
        fun b => Tree.cut (pick (r.den γ) (r'.den γ) b) := by
  rw [CTm.proof_den_choice]
  show Tree.cut (Tree.bind (Tree.thrF (Tree.node (R := I.sig.R)
    (inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ)) Tree.ret)) _) = _
  have e1 := Tree.thrF_node_mk (𝔸 := 𝔸) (Fml := T.Fml) (S := I.sig) (.inr (.inhale _))
    (choiceFam I γ) Tree.ret
  refine (congrArg (fun t => Tree.cut (Tree.bind t (pick (r.den γ) (r'.den γ)))) e1).trans ?_
  refine (congrArg Tree.cut (Tree.bind_node _ _ _)).trans ?_
  refine (Tree.cut_node _ _ _).trans ?_
  exact congrArg (Tree.node _) (funext fun b =>
    congrArg Tree.cut ((congrArg (fun t => Tree.bind t _) (Tree.thrF_ret b)).trans
      (Tree.ret_bind _ _)))

theorem proof_supp_choice_emp (b : I.ty (.sum .unit .unit)) :
    supp (𝔸 := 𝔸) ((b, (emp : W)) : I.ty (.sum .unit .unit) × W) = ∅ := by
  have hb : supp (𝔸 := 𝔸) b = ∅ :=
    Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => by rcases b with u | u <;> rfl)
  have he : supp (𝔸 := 𝔸) (emp : W) = ∅ :=
    Finset.subset_empty.1 (supp_subset (t := ∅) fun π _ => NomSepAlg.smul_emp π)
  rw [supp_prod, hb, he, Finset.union_empty]

theorem proof_mem_inhaleSet_choice (γ : I.env Γ) (b : I.ty (.sum .unit .unit)) (w : W) :
    Res.mk (∅ : Finset 𝔸) (b, w) ∈ inhaleSet (choiceFam I γ) w := by
  refine ⟨b, emp, w, rfl, join_emp w, ?_, ?_⟩
  · rw [proof_supp_choice_emp, Finset.empty_sdiff]
    exact Finset.disjoint_empty_left _
  · rw [proof_supp_choice_emp, Finset.empty_sdiff]

theorem proof_inhaleSet_choice_state (γ : I.env Γ) {b : I.ty (.sum .unit .unit)} {w w' : W}
    {B : Finset 𝔸} (h : Res.mk B (b, w') ∈ inhaleSet (choiceFam I γ) w)
    (hB : Disjoint B (supp w)) : w' = w := by
  obtain ⟨a, p₀, wp, hp, hj, -, heq⟩ := h
  obtain rfl : p₀ = emp := hp
  obtain rfl : wp = w := join_func hj (join_emp w)
  rw [proof_supp_choice_emp, Finset.empty_sdiff] at heq
  obtain ⟨π, hπ, hfix, -, -⟩ := Res.exists_perm_of_mk_eq heq (supp wp) hB
    (Finset.disjoint_empty_left _)
  have e : π • w' = wp := congrArg Prod.snd hπ
  have e' : π • wp = wp := smul_eq_of_fixes_supp fun a ha => hfix a ha
  exact smul_left_cancel π (e.trans e'.symm)

theorem Model.proof_step_choice {X : Type} [Nominal 𝔸 X] (γ : I.env Γ)
    (κ : I.ty (.sum .unit .unit) → Tree I.sig.R X) {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (Tree.node (R := I.sig.R)
      (inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ)) κ))
    (b : I.ty (.sum .unit .unit)) (w : W) :
    I.Mt.Step (Tree.node (R := I.sig.R)
      (inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ)) κ) w ∅ (κ b) w := by
  exact ⟨inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ), κ, _, b, rfl,
    Machine.withGhostT_step_inhale _ w, proof_mem_inhaleSet_choice γ b w, Finset.empty_subset _,
    ⟨s, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩

theorem proof_refNom_cut_choice (r r' : CTm T Γ l .reg) (γ : I.env Γ) (D : Finset 𝔸) (h : W)
    (b : I.ty (.sum .unit .unit)) :
    I.Mt.RefNom D (Tree.cut (pick (r.den γ) (r'.den γ) b))
      (Tree.cut ((CTm.choice r r').den γ)) h := by
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := T.Fml) (CTm.supports_den (CTm.choice r r') γ)
  rw [CTm.proof_cut_den_choice] at hsup ⊢
  exact Machine.RefNom.of_step fun g w _ =>
    Model.proof_step_choice γ (fun b => Tree.cut (pick (r.den γ) (r'.den γ) b)) hsup b w

section Self

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p) {L : LTyR T.parts Γ l}

include hW1 in
theorem proof_agreeAt_choice_self (r : CTm T Γ l .reg) (P : CAssn T Γ) :
    AgreeAt (CTm.choice r r) r P := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance,
    Tree.bind (I.inhale (.sum .unit .unit) (choiceFam I γ)) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun _ _ => ?_⟩
  · rw [CTm.proof_den_choice, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [Tree.thrF_ret, Tree.ret_bind]
    rcases b with u | u <;> rfl
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (s := (↑D : Set 𝔸)) (t := (↑D : Set 𝔸))
      ((supports_inhale (Assn.emp : Assn I (.sum .unit .unit :: Γ)) γ).mono
        (Finset.coe_subset.2 hD))
      (fun π _ _ => Tree.smul_ret π _ :
        FunSupports (↑D : Set 𝔸)
          fun _ : I.ty (.sum .unit .unit) => (Tree.ret PUnit.unit : I.T PUnit))
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_op_discard (M := I.Mt) hW1
      (a := inhA (actSigOf S I.base) (.sum .unit .unit) (choiceFam I γ))
      (supp_subset fun _ _ => rfl) fun g w _ =>
        ⟨_, Machine.withGhostT_step_inhale _ w,
          ⟨_, proof_mem_inhaleSet_choice (I := I) γ (.inl PUnit.unit) w⟩,
          fun B b w' hm _ hd => proof_inhaleSet_choice_state (I := I) γ hm hd⟩

end Self

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}

include hE hI hW1 hL

theorem CRefReg.proof_of_choice {P : CAssn T Γ} {r r' : CTm T Γ l .reg} {L₂ : LTyR T.parts Γ l}
    {δ' : Fx} (hle : TEqAt L (CTm.choice r r') r' P)
    (heff' : CEffReg (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det) :
    CRefReg r r' P := fun γ q hq D hD hqD =>
  (proof_refNom_cut_choice r r' γ D q.1.1 (.inl PUnit.unit)).trans
    (Machine.TEq.refNom_cut (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
      (Model.mt_persAct hL hW1) (hle γ q hq D hD hqD)
      (Machine.PiSafe.det_ends (heff' .det hdet γ q hq D hD hqD)))

end Laws

end Ref

end SSA
