module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffEx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffEx.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSem I}
  {l k k' : S.LTy}
  {L : LTyR T.parts Γ l} {A : S.Ty}

theorem proof_supports_postE (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postE L γ o π) :=
  supports_set fun σ hσ y ⟨⟨O', hy, hro⟩, hfx⟩ => ⟨⟨O', by
    have := LTyR.at_smul_mem σ L γ y.1 _ hy
    rwa [smul_eq_of_fixes_supp hσ] at this, hro⟩, by
    show (L.fx (σ • y.1)).has π
    rw [LTyR.fx_smul]
    exact hfx⟩

theorem _root_.SSA.Designated.SC.CEffLab.proof_meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLab Es L t M) (h' : CEffLab Es L t M') : CEffLab Es L t (M.meet M') :=
  fun π γ e hπ q hq D hD hqD => by
    rw [LTyR.fx_meet] at hπ
    rw [LTyR.at_meet] at hq
    exact hq.elim (fun h1 => h π γ e (Fx.has_both.1 hπ).1 q h1 D hD hqD)
      fun h1 => h' π γ e (Fx.has_both.1 hπ).2 q h1 D hD hqD

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem _root_.SSA.Designated.SC.CEffReg.proof_ex {r : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)} {δ : Fx}
    (h : CEffReg Es L.wk r.wkG P δ) : CEffReg Es L r P.ex δ := fun π hπ γ q hq D hD hqD => by
  obtain ⟨a, ha⟩ := hq
  have h1 := h π hπ (γ, a) q ha (D ∪ supp a)
    (by rw [supp_cons]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left)
  unfold SC.EffAt at h1 ⊢
  rw [CTm.den_wkG, postE_wk] at h1
  exact Machine.PiSafeRev.conseq
    (Machine.PiSafeRev.forget_names (Model.mt_equivariant hE) hW1 (Es.names π) (thrGen_smul π)
      T.sem_smul (supports_mono hD (proof_supports_postE L γ q.2 π)) (supports_emptyParts _)
      (supports_mono hD (r.supports_den γ)) hqD h1)
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem _root_.SSA.Designated.SC.CEffLab.proof_ex {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CEffLab Es L.wk t.wkG M) : CEffLab Es L t M.ex := fun π γ e hπ q hq D hD hqD => by
  rw [LTyR.fx_ex] at hπ
  rw [LTyR.at_ex] at hq
  obtain ⟨a, ha⟩ := hq
  have h1 := h π (γ, a) e hπ q ha (D ∪ supp a)
    (by
      rw [supp_cons]
      intro b hb
      have := @hD b
      simp only [Finset.mem_union] at hb this ⊢
      tauto)
    (hqD.trans Finset.subset_union_left)
  unfold SC.EffAt at h1 ⊢
  rw [CTm.den_wkG, postE_wk] at h1
  exact Machine.PiSafeRev.conseq
    (Machine.PiSafeRev.forget_names (Model.mt_equivariant hE) hW1 (Es.names π) (thrGen_smul π)
      T.sem_smul (supports_mono (Finset.subset_union_left.trans hD) (proof_supports_postE L γ q.2 π))
      (supports_emptyParts _) (supports_mono hD ((t.funSupports_den γ).apply e)) hqD h1)
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem _root_.SSA.Designated.SC.CEffLab.proof_fixTotal {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hs : CEffLab Es L s K) (ht : CEffLab Es (.prod K.wk (M.lower ρ hρ)) t.wkG M) :
    CEffLab Es L (.fix s t) M.ex := by
  have h1 : CEffLab Es (LTyR.prod K M.ex).wk t.wkG M := by
    refine ht.narrow (fun γ e => ?_) fun _ e _ => ?_
    · cases e with
      | inl e => exact subset_rfl
      | inr e =>
        intro w hw
        show w ∈ (M.ex.wk (A := O)).at γ e
        have hw' : w ∈ (M.lower ρ hρ).at (γ.1, γ.2) e := hw
        rw [LTyR.at_lower] at hw'
        obtain ⟨m, -, hm⟩ := hw'
        rw [LTyR.at_wk, LTyR.at_ex]
        exact ⟨m, hm⟩
    · cases e with
      | inl e => exact Fx.le_refl _
      | inr e =>
        show ((M.ex.wk (A := O)).fx e).le ((M.lower ρ hρ).fx e)
        rw [LTyR.fx_wk, LTyR.fx_ex, LTyR.fx_lower]
        exact Fx.le_refl _
  exact CEffLab.fix hW1 hs (CEffLab.proof_ex hE hW1 h1)

end Ref

end SSA.Designated
