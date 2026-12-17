module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderGen.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

namespace ClosedRunsProofs

theorem effAtR_thrNodeOf {k : ThrKind.{0}} {v : ThrKind.ArgF 𝔸 T.Fml k}
    {κ : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ → T.Tr (I.lab l)} {D sd : Finset 𝔸}
    {q : LPart 𝔸 W T.Fml} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hs : I.Mt.SafeDRev T.sem (fun D' => {y | EffAtR .nb L D' (κ y.1) (y.2, q.2)}) (fun _ => ∅) D
      (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1)
    (hop : ∀ Post : Finset 𝔸 → Set ((thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ × Part 𝔸 W T.Fml),
      SSA.Pool.ValidRuns I.Mt T.sem Post (fun _ => ∅) D
        (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1 →
      SSA.Pool.NbR I.Mt T.sem (fun _ => ∅) D
        (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1) :
    EffAtR .nb L D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) q := by
  have hv := Machine.SafeDRev.validRuns
    (Q := fun D' => {y : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ × Part 𝔸 W T.Fml |
      EffAtR .nb L D' (κ y.1) (y.2, q.2)})
    (fun D₁ D₂ h12 y hy => EffAtR.mono hy h12)
    (fun _ _ _ => Set.Subset.rfl) hs
  have e : Tree.bind (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) κ =
      Tree.node ⟨.inr k, v⟩ κ := by
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  have hx : ExitsAt .nb L D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) q := by
    rw [← e]
    exact SSA.Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hκ hsd hv fun D' z r _ _ hm => hm.1
  exact ⟨hx, SSA.Pool.NbR.node hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hκ hsd hv (hop _ hv)
    (fun D' r p' _ _ hm => hm.2) hx.univ⟩

theorem acquire1 {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {δ : Fx}
    (hr : CEffRegR L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA 1 one_pos (le_refl 1) v.lg R)).star F) δ) :
    CEffRegR L (.acquire v r)
      (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) (Fx.nbOnly.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπg, hπδ⟩ := Fx.has_both.1 hπ
    obtain rfl := Fx.eq_nb_of_nbOnly hπg
    obtain ⟨q₁, f, ⟨qo, qc, ⟨ho1, ho2⟩, ⟨hc1, hc2, hc3⟩, hj₁⟩, hf, hj⟩ := hq
    have h11 : q₁.1 = cellAt 1 one_pos (le_refl 1) false v.lg R γ := by
      have := hj₁.1
      rw [ho1, hc1] at this
      exact join_func this (join_comm (join_emp _))
    have h12 : q₁.2 = Obs.obs m O := by
      have := hj₁.2
      rw [ho2, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v.lg γ)) (LCell.full false (R.at γ))) q.1 := by
      have := hj.1
      rw [h11] at this
      exact join_comm this
    have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := by
      rw [psupp hW1 hj.1] at hqD
      exact Finset.union_subset_right hqD
    have hcD : supp (𝔸 := 𝔸) (cell W (T.lckN.nm (I.val v.lg γ)) (LCell.full false (R.at γ))) ⊆ D := by
      rw [psupp hW1 hj1] at hqD
      exact Finset.union_subset_right hqD
    have hs := supports_mono hD ((CTm.acquire v r).supports_den γ)
    rw [CTm.den_acquire] at hs ⊢
    refine effAtR_thrNodeOf hE hI hW1 hL (sd := supp γ)
      (fun π hπ _ => r.supports_den γ π hπ) hD
      (Machine.SafeDRev.fold (Machine.safeDF_acquireRev (Tree.supports_op (Tree.supports_node_act hs))
        (cl := LCell.full false (R.at γ)) rfl hj1
        fun pR hpR p₁ p' hp₁ hp' =>
          Machine.safeD_retRev (Tree.supports_ret_iff.2 fun π _ => rfl) ?_))
      (fun _ hv => SSA.Pool.NbR.acquireFull hW1 hj1 hv)
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D ∪ supp pR := by
      rw [psupp hW1 hp', psupp hW1 hp₁, supp_cell_setHeld]
      exact Finset.union_subset_union_left (Finset.union_subset hfD hcD)
    have hmem : ((p', Obs.obs m (insert R.lv O)) : LPart 𝔸 W T.Fml) ∈
        ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
          (heldA 1 one_pos (le_refl 1) v.lg R)).star F).sat γ := by
      obtain ⟨p₂, h3, h4⟩ : ∃ p₂, Join pR (cellAt 1 one_pos (le_refl 1) true v.lg R γ) p₂ ∧
          Join p₂ f.1 p' := by
        obtain ⟨p₂, h3, h4⟩ := join_assoc hp₁ hp'
        exact ⟨p₂, join_comm h3, join_comm h4⟩
      refine ⟨(p₂, Obs.obs m (insert R.lv O)), f,
        ⟨(pR, Obs.obs m (insert R.lv O)), (cellAt 1 one_pos (le_refl 1) true v.lg R γ, Obs.none),
          ⟨(emp, Obs.obs m (insert R.lv O)), (pR, Obs.none), ⟨rfl, rfl⟩, ⟨hpR, rfl⟩,
            join_comm (join_emp _), Obs.join_none_right _⟩,
          ⟨rfl, rfl, hc3⟩, h3, Obs.join_none_right _⟩, hf, h4, ?_⟩
      show Join (Obs.obs m (insert R.lv O)) f.2 (Obs.obs m (insert R.lv O))
      rw [hf2]
      exact Obs.join_none_right _
    exact hr .nb hπδ γ (p', Obs.obs m (insert R.lv O)) hmem (D ∪ supp pR)
      (hD.trans Finset.subset_union_left) hp'D

end ClosedRunsProofs

end SSA.V4b3f8f5b.SC
