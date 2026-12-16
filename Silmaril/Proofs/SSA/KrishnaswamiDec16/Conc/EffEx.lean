module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffEx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ren.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesTotal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffEx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Es : EffSemD16 I} {l k k' : S.LTy}
  {L : LTyRD16 T.parts Γ l} {A : S.Ty}

theorem proof_supports_postED16 (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postED16 L γ o π) :=
  supports_set fun σ hσ y ⟨⟨O', hy, hro⟩, hfx⟩ => ⟨⟨O', by
    have := LTyRD16.at_smul_mem σ L γ y.1 _ hy
    rwa [smul_eq_of_fixes_supp hσ] at this, hro⟩, by
    show (L.fx (σ • y.1)).has π
    rw [LTyRD16.fx_smul]
    exact hfx⟩

theorem CEffLabD16.proof_meet {M M' : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)}
    (h : CEffLabD16 Es L t M) (h' : CEffLabD16 Es L t M') : CEffLabD16 Es L t (M.meet M') :=
  fun π γ e hπ q hq D hD hqD => by
    rw [LTyRD16.fx_meet] at hπ
    rw [LTyRD16.at_meet] at hq
    exact hq.elim (fun h1 => h π γ e (Fx.has_both.1 hπ).1 q h1 D hD hqD)
      fun h1 => h' π γ e (Fx.has_both.1 hπ).2 q h1 D hD hqD

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem CEffRegD16.proof_ex {r : CTmD16 T Γ l .reg} {P : CAssnD16 T (A :: Γ)} {δ : Fx}
    (h : CEffRegD16 Es L.wk r.wk P δ) : CEffRegD16 Es L r P.ex δ := fun π hπ γ q hq D hD hqD => by
  obtain ⟨a, ha⟩ := hq
  have h1 := h π hπ (γ, a) q ha (D ∪ supp a)
    (by rw [supp_consD16]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left)
  unfold EffAtD16 at h1 ⊢
  rw [CTmD16.den_wk, postE_wkD16] at h1
  exact Machine.PiSafeRev.conseq
    (Machine.PiSafeRev.forget_names (ModelD16.mt_equivariant hE) hW1 (Es.names π) (thrGen_smul π)
      T.sem_smul (supports_mono hD (proof_supports_postED16 L γ q.2 π)) (supports_emptyPartsD16 _)
      (supports_mono hD (r.supports_den γ)) hqD h1)
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem CEffLabD16.proof_ex {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k}
    (h : CEffLabD16 Es L.wk t.wk M) : CEffLabD16 Es L t M.ex := fun π γ e hπ q hq D hD hqD => by
  rw [LTyRD16.fx_ex] at hπ
  rw [LTyRD16.at_ex] at hq
  obtain ⟨a, ha⟩ := hq
  have h1 := h π (γ, a) e hπ q ha (D ∪ supp a)
    (by
      rw [supp_consD16]
      intro b hb
      have := @hD b
      simp only [Finset.mem_union] at hb this ⊢
      tauto)
    (hqD.trans Finset.subset_union_left)
  unfold EffAtD16 at h1 ⊢
  rw [CTmD16.den_wk, postE_wkD16] at h1
  exact Machine.PiSafeRev.conseq
    (Machine.PiSafeRev.forget_names (ModelD16.mt_equivariant hE) hW1 (Es.names π) (thrGen_smul π)
      T.sem_smul (supports_mono (Finset.subset_union_left.trans hD) (proof_supports_postED16 L γ q.2 π))
      (supports_emptyPartsD16 _) (supports_mono hD ((t.funSupports_den γ).apply e)) hqD h1)
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem CEffLabD16.proof_fixTotal {O : S.Ty} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'}
    {s : CTmD16 T Γ l (.lab k)} {t : CTmD16 T Γ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hs : CEffLabD16 Es L s K) (ht : CEffLabD16 Es (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    CEffLabD16 Es L (.fix s t) M.ex := by
  have h1 : CEffLabD16 Es (LTyRD16.prod K M.ex).wk t.wk M := by
    refine ht.narrow (fun γ e => ?_) fun _ e _ => ?_
    · cases e with
      | inl e => exact subset_rfl
      | inr e =>
        intro w hw
        show w ∈ (M.ex.wk (A := O)).at γ e
        have hw' : w ∈ (M.lower ρ hρ).at (γ.1, γ.2) e := hw
        rw [LTyRD16.at_lower] at hw'
        obtain ⟨m, -, hm⟩ := hw'
        rw [LTyRD16.at_wk, LTyRD16.at_ex]
        exact ⟨m, hm⟩
    · cases e with
      | inl e => exact Fx.le_refl _
      | inr e =>
        show ((M.ex.wk (A := O)).fx e).le ((M.lower ρ hρ).fx e)
        rw [LTyRD16.fx_wk, LTyRD16.fx_ex, LTyRD16.fx_lower]
        exact Fx.le_refl _
  exact CEffLabD16.fix hW1 hs (CEffLabD16.proof_ex hE hW1 h1)

end Ref

end SSA
