module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffValid.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

variable (Es : EffSemD16 I)

variable {Es}

section Rules

variable {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem CEffLab9BA.proof_stoup (L : LTyRD16 T.parts Γ l) : CEffLab9BA (ξ := ξ) Es L .stoup L :=
  fun π γ e hπ q hq D hD _ => by
    obtain ⟨O, hO⟩ := q.2.exists_set
    refine Machine.piSafe_retRev (supports_ret_of (Finset.subset_union_right.trans hD))
      ((Es.laws π).ret _ _ _) ⟨⟨O, ?_, fun _ => hO⟩, hπ⟩
    show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ e
    rw [hO]
    exact hq

theorem CEffLab9BA.proof_pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ l (.lab k')} (ht : CEffLab9BA Es L t M₁)
    (hs : CEffLab9BA Es L s M₂) : CEffLab9BA Es L (.pair t s) (.prod M₁ M₂) :=
  fun π γ e hπ q hq D hD hqD => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht π γ e hπ q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs π γ e hπ q hq D (by rw [← e1]; exact hD) hqD

theorem CEffLab9BA.proof_lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r : CTm9BA T (A :: Γ) ξ.c l .reg} {φ : Fx}
    (h : CEffReg9BA Es L.wk r P φ) : CEffLab9BA Es L (.lam r) (.arr A P φ) :=
  fun π γ a hπ q hq D hD hqD => by
    have := h π hπ (γ, a) q hq D (by rw [supp_consD16]; exact hD) hqD
    unfold EffAtD16 at this ⊢
    rwa [postE_wkD16] at this

theorem CEffLab9BA.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {M : LTyRD16 T.parts Γ k} {t : CTm9BA T Γ ξ l (.lab k)} (h : CEffLab9BA Es L t M) (F : CAssnD16 T Γ) :
    CEffLab9BA Es (L.star F) t (M.star F) := fun π γ e hπ q hq D hD hqD => by
  rw [LTyRD16.at_star] at hq
  rw [LTyRD16.fx_star] at hπ
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact (h π γ e hπ q₁ hq₁ D hD ((supp_left_of_joinD16 hW1 hj).trans hqD)).frame hW1 hLoc hf hj

theorem CEffLab9BA.proof_fix (hW1 : NomSepAlg.W1 𝔸 W) {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'}
    {s : CTm9BA T Γ ξ l (.lab k)} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} (hs : CEffLab9BA Es L s K)
    (ht : CEffLab9BA Es (.prod K M) t M) : CEffLab9BA Es L (.fix s t) M :=
  fun π γ e hπ q hq D hD hqD => by
    have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
    obtain ⟨O₀, hO₀⟩ := q.2.exists_set
    -- the loop, for the postcondition of `K` with the names of the part known
    have hloop : I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π)
        (fun D => {y | y ∈ postED16 K γ q.2 π ∧ supp y.2 ⊆ D}) (fun _ => ∅) D
        (Tree.dagger (t.den γ) e) q.1 := by
      refine Machine.PiSafeRev.dagger (Es.laws π) (t.funSupports_den γ)
        (J := fun D => {y | y ∈ postED16 M γ q.2 π ∧ supp y.2 ⊆ D})
        (fun D' x p hsc hx hm => ?_) hsub
        (supports_ret_of (Finset.subset_union_right.trans hD))
        ⟨⟨⟨O₀, by rw [hO₀]; exact hq, fun _ => hO₀⟩, hπ⟩, hqD⟩
      obtain ⟨⟨⟨O, hO, hro⟩, hπx⟩, hp⟩ := hm
      have h1 := ht π γ x hπx (p, q.2.set O) hO D'
        (Finset.union_subset hsc (supp_of_supports_ret hx)) hp
      refine Machine.PiSafeRev.conseq (h1.names hW1 hp) (fun D'' y hy => ?_) fun _ => subset_rfl
      obtain ⟨hy1, hy2⟩ := hy
      have hy1' : y ∈ postED16 (LTyRD16.prod K M) γ q.2 π := by
        rw [← postE_setD16 _ _ _ _ _ hro]
        exact hy1
      obtain ⟨⟨O', hO', hro'⟩, hπy⟩ := hy1'
      rw [LTyRD16.fx_prod] at hπy
      obtain ⟨z, p'⟩ := y
      cases z with
      | inl a => exact ⟨⟨⟨O', hO', hro'⟩, hπy⟩, hy2⟩
      | inr b => exact ⟨⟨⟨O', hO', hro'⟩, hπy⟩, hy2⟩
    -- then the label term `s`
    refine Machine.PiSafeRev.bind (Es.laws π) (s.funSupports_den γ) hsub hloop
      fun D' x p' hDD hx hm => ?_
    obtain ⟨⟨⟨O, hO, hro⟩, hπx⟩, hp'⟩ := hm
    have := hs π γ x hπx (p', q.2.set O) hO D'
      (Finset.union_subset (hsub.trans hDD) (supp_of_supports_ret hx)) hp'
    unfold EffAtD16 at this
    rwa [postE_setD16 _ _ _ _ _ hro] at this

theorem CEffReg9BA.proof_app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t : CTm9BA T Γ ξ l (.lab (.arr A))} (h : CEffLab9BA Es L t (.arr A P φ)) (v : Tm S .pure ξ.ctx A) :
    CEffReg9BA Es L (.app t v) (P.subst v.lg) φ := fun π hπ γ q hq D hD hqD => by
  have hq' : q ∈ P.sat (γ, T.parts.val v.lg γ) := hq
  rw [T.val_eq] at hq'
  exact h π γ (I.val v.lg γ) hπ q hq' D (Finset.union_subset hD ((supp_valD16 v.lg γ).trans hD)) hqD

theorem CEffReg9BA.proof_let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx A} {δ : Fx}
    {r : CTm9BA T (A :: Γ) ξ.c l .reg} (h : CEffReg9BA Es L.wk r (P.wk.and (AssnD16.eqTop v.lg)) δ) :
    CEffReg9BA Es L (.let_ v r) P δ := fun π hπ γ q hq D hD hqD => by
  have := h π hπ (γ, I.val v.lg γ) q ⟨hq, (T.val_eq v.lg γ).symm⟩ D
    (by rw [supp_cons_valD16]; exact hD) hqD
  unfold EffAtD16 at this ⊢
  rwa [postE_wkD16] at this

theorem CEffReg9BA.proof_letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.prod A B)} {δ : Fx}
    {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEffReg9BA Es L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v.lg)) δ) :
    CEffReg9BA Es L (.letpair v r) P δ := fun π hπ γ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v.lg γ).1 ∪ supp (I.val v.lg γ).2 := by
      have := supp_consD16 (Γ := A :: Γ) (A := B) ((γ, (I.val v.lg γ).1) : I.env (A :: Γ))
        (I.val v.lg γ).2
      rw [supp_consD16] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v.lg γ).1 ∪ supp (I.val v.lg γ).2 = supp (I.val v.lg γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_valD16 v.lg γ)
  have := h π hπ ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) q ⟨hq, T.val_eq v.lg γ⟩ D
    (by rw [e1]; exact hD) hqD
  unfold EffAtD16 at this ⊢
  rwa [postE_wkD16, postE_wkD16] at this

theorem CEffReg9BA.proof_case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.sum A B)} {δ : Fx}
    {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h₁ : CEffReg9BA Es L.wk r₁ (P.wk.and (AssnD16.inlTop v.lg)) δ)
    (h₂ : CEffReg9BA Es L.wk r₂ (P.wk.and (AssnD16.inrTop v.lg)) δ) :
    CEffReg9BA Es L (.case v r₁ r₂) P δ := fun π hπ γ q hq D hD hqD => by
  have hs := supp_valD16 v.lg γ
  unfold EffAtD16
  simp only [CTm9BA.den]
  cases hv : I.val v.lg γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ π hπ (γ, a) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_consD16]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold EffAtD16 at this
    rwa [postE_wkD16] at this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ π hπ (γ, b) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_consD16]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold EffAtD16 at this
    rwa [postE_wkD16] at this

end Rules

end Ref

end SSA
