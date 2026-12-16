module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Safety.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Safety.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

variable {Γ : Ctx S}

namespace SafeRel

variable (R : SafeRel T)

variable {R} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem ValidLab.proof_pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ l (.lab k')} (ht : R.ValidLab L t M₁)
    (hs : R.ValidLab L s M₂) : R.ValidLab L (.pair t s) (.prod M₁ M₂) :=
  fun γ e ρ hρ D hD hK => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht γ e ρ hρ D (by rw [← e1]; exact hD) hK
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs γ e ρ hρ D (by rw [← e1]; exact hD) hK

theorem ValidLab.proof_frame (hf : R.Frame) {M : LTyRD16 T.parts Γ k} {t : CTm9BA T Γ ξ l (.lab k)}
    (h : R.ValidLab L t M) (F : CAssnD16 T Γ) : R.ValidLab (L.star F) t (M.star F) :=
  fun γ e ρ hρ D hD hK => by
    rw [LTyRD16.at_star] at hρ
    have h1 := hf (Post := L.at γ) (fun ρ₁ h₁ hK₁ => h γ e ρ₁ h₁ D hD hK₁) hρ hK
    have e1 : (L.star F).at γ = fun e => SepAlg.star (L.at γ e) (F.sat γ) :=
      funext fun e => LTyRD16.at_star L F γ e
    rw [e1]
    exact h1

theorem ValidLab.proof_slet (hs : R.Seq) {M : LTyRD16 T.parts Γ k} {K : LTyRD16 T.parts Γ k'}
    {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ k (.lab k')} (ht : R.ValidLab L t M)
    (hs' : R.ValidLab M s K) : R.ValidLab L (.slet t s) K := fun γ e ρ hρ D hD hK =>
  hs (t.funSupports_den γ) (postSupp_at M γ) (Finset.subset_union_left.trans hD) hK
    (hs' γ e ρ hρ D hD hK) fun x ρ' D' hDD hx hK' hρ' =>
      ht γ x ρ' hρ' D' (Finset.union_subset ((Finset.subset_union_left.trans hD).trans hDD) hx) hK'

theorem ValidLab.proof_fix (hl : R.Loop) (hs : R.Seq) {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'}
    {s : CTm9BA T Γ ξ l (.lab k)} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} (hs' : R.ValidLab L s K)
    (ht : R.ValidLab (.prod K M) t M) : R.ValidLab L (.fix s t) M := fun γ e ρ hρ D hD hK => by
  have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
  have e1 : (LTyRD16.prod K M).at γ = Sum.elim (K.at γ) (M.at γ) := funext fun z => by
    cases z <;> rfl
  have hloop : R.safe (K.at γ) D (Tree.dagger (t.den γ) e) ρ :=
    hl (t.funSupports_den γ) (postSupp_at K γ) (postSupp_at M γ) hsub
      (fun x ρ' D' hsD hx hK' hρ' => by
        have := ht γ x ρ' hρ' D' (Finset.union_subset hsD hx) hK'
        rwa [e1] at this)
      (Finset.subset_union_right.trans hD) hK hρ
  exact hs (s.funSupports_den γ) (postSupp_at K γ) hsub hK hloop fun x ρ' D' hDD hx hK' hρ' =>
    hs' γ x ρ' hρ' D' (Finset.union_subset (hsub.trans hDD) hx) hK'

theorem ValidLab.proof_fixT (hl : R.LoopT) (hs : R.Seq) (hm : R.KnMono) {O : S.Ty}
    {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'} {s : CTm9BA T Γ ξ l (.lab k)}
    {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} (r : T.parts.ty O → T.parts.ty O → Prop)
    (hr : ∀ (π : FinPerm 𝔸) m n, r m n → r (π • m) (π • n)) (hwf : WellFounded r)
    (hs' : R.ValidLab L s K) (ht : R.ValidLab (.prod K.wk (M.lower r hr)) t.wkG M) :
    R.ValidLab L (.fix s t) M.ex := fun γ e ρ hρ D hD hK => by
  rw [LTyRD16.at_ex] at hρ
  obtain ⟨n₀, hρ⟩ := hρ
  have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
  have hM : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸), π a = a) →
      ∀ (n : I.ty O) (x : I.lab k') (q : LPart 𝔸 W T.Fml), q ∈ M.at (γ, n) x →
      π • q ∈ M.at (γ, π • n) (π • x) := fun π hπ n x q hq => by
    have := LTyRD16.at_smul_mem π M (γ, n) x q hq
    have e1 : π • ((γ, n) : I.env (O :: Γ)) = (γ, π • n) :=
      Prod.ext (smul_eq_of_fixes_supp hπ) rfl
    rwa [e1] at this
  have hloop : R.safe (K.at γ) D (Tree.dagger (t.den γ) e) ρ := by
    refine hl (N := I.ty O) (M := fun n => M.at (γ, n)) r hr hwf (t.funSupports_den γ)
      (postSupp_at K γ) hM hsub (fun n x ρ' D' hsD hx hK' hρ' => ?_)
      (Finset.subset_union_right.trans hD) hK hρ
    have e0 : supp (𝔸 := 𝔸) ((γ, n) : I.env (O :: Γ)) = supp γ ∪ supp n :=
      supp_consD16 (A := O) γ n
    have hsup : supp (𝔸 := 𝔸) ((γ, n) : I.env (O :: Γ)) ∪ supp x ⊆ D' ∪ supp n := by
      rw [e0]
      exact Finset.union_subset (Finset.union_subset_union_left hsD)
        (hx.trans Finset.subset_union_left)
    have h1 := ht (γ, n) x ρ' hρ' (D' ∪ supp n) hsup (hm Finset.subset_union_left hK')
    rw [CTm9BA.den_wkG] at h1
    have e1 : (LTyRD16.prod (K.wk (A := O)) (M.lower r hr)).at ((γ, n) : I.env (O :: Γ)) =
        Sum.elim (K.at γ) fun y => {q | ∃ n', r n' n ∧ q ∈ M.at (γ, n') y} := funext fun z => by
      cases z with
      | inl a => exact LTyRD16.at_wk K _ a
      | inr b => exact LTyRD16.at_lower r hr M γ n b
    rwa [e1] at h1
  exact hs (s.funSupports_den γ) (postSupp_at K γ) hsub hK hloop fun x ρ' D' hDD hx hK' hρ' =>
    hs' γ x ρ' hρ' D' (Finset.union_subset (hsub.trans hDD) hx) hK'

theorem ValidLab.proof_ex (hf : R.Forget) (hm : R.KnMono) {A : S.Ty} {t : CTm9BA T Γ ξ l (.lab k)}
    {M : LTyRD16 T.parts (A :: Γ) k} (h : R.ValidLab L.wk t.wkG M) : R.ValidLab L t M.ex :=
  fun γ e ρ hρ D hD hK => by
    rw [LTyRD16.at_ex] at hρ
    obtain ⟨a, ha⟩ := hρ
    have h1 := h (γ, a) e ρ ha (D ∪ supp a)
      (by
        rw [supp_consD16]
        intro b hb
        have := @hD b
        simp only [Finset.mem_union] at hb this ⊢
        tauto)
      (hm Finset.subset_union_left hK)
    rw [CTm9BA.den_wkG, at_wk_fun] at h1
    exact hf ((postSupp_at L γ).mono (Finset.subset_union_left.trans hD))
      (supports_mono hD ((t.funSupports_den γ).apply e)) Finset.subset_union_left hK h1

theorem ValidReg.proof_app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t : CTm9BA T Γ ξ l (.lab (.arr A))} (h : R.ValidLab L t (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : R.ValidReg L (.app t v) (P.subst v.lg) := fun γ ρ hρ D hD hK => by
  have hρ' : R.er ρ ∈ P.sat (γ, T.parts.val v.lg γ) := hρ
  rw [T.val_eq] at hρ'
  exact h γ (I.val v.lg γ) ρ hρ' D (Finset.union_subset hD ((supp_valD16 v.lg γ).trans hD)) hK

theorem ValidReg.proof_let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx A}
    {r : CTm9BA T (A :: Γ) ξ.c l .reg} (h : R.ValidReg L.wk r (P.wk.and (AssnD16.eqTop v.lg))) :
    R.ValidReg L (.let_ v r) P := fun γ ρ hρ D hD hK => by
  have := h (γ, I.val v.lg γ) ρ ⟨hρ, (T.val_eq v.lg γ).symm⟩ D
    (by rw [supp_cons_valD16]; exact hD) hK
  rwa [at_wk_fun] at this

theorem ValidReg.proof_letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : R.ValidReg L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v.lg))) :
    R.ValidReg L (.letpair v r) P := fun γ ρ hρ D hD hK => by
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
  have := h ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) ρ ⟨hρ, T.val_eq v.lg γ⟩ D
      (by rw [e1]; exact hD) hK
  rwa [at_wk_fun, at_wk_fun] at this

theorem ValidReg.proof_case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h₁ : R.ValidReg L.wk r₁ (P.wk.and (AssnD16.inlTop v.lg)))
    (h₂ : R.ValidReg L.wk r₂ (P.wk.and (AssnD16.inrTop v.lg))) :
    R.ValidReg L (.case v r₁ r₂) P := fun γ ρ hρ D hD hK => by
  have hs := supp_valD16 v.lg γ
  simp only [CTm9BA.den]
  cases hv : I.val v.lg γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ (γ, a) ρ ⟨hρ, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_consD16]; exact Finset.union_subset hD (e1.trans hD)) hK
    rwa [at_wk_fun] at this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ (γ, b) ρ ⟨hρ, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_consD16]; exact Finset.union_subset hD (e1.trans hD)) hK
    rwa [at_wk_fun] at this

theorem ValidReg.proof_frame (hf : R.Frame) {P : CAssnD16 T Γ} {r : CTm9BA T Γ ξ l .reg}
    (h : R.ValidReg L r P) (F : CAssnD16 T Γ) : R.ValidReg (L.star F) r (P.star F) :=
  fun γ ρ hρ D hD hK => by
    have h1 := hf (Post := L.at γ) (fun ρ₁ h₁ hK₁ => h γ ρ₁ h₁ D hD hK₁) hρ hK
    have e1 : (L.star F).at γ = fun e => SepAlg.star (L.at γ e) (F.sat γ) :=
      funext fun e => LTyRD16.at_star L F γ e
    rw [e1]
    exact h1

theorem ValidReg.proof_ex (hf : R.Forget) (hm : R.KnMono) {A : S.Ty} {r : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T (A :: Γ)} (h : R.ValidReg L.wk r.wkG P) : R.ValidReg L r P.ex :=
  fun γ ρ hρ D hD hK => by
    obtain ⟨a, ha⟩ := hρ
    have h1 := h (γ, a) ρ ha (D ∪ supp a)
      (by rw [supp_consD16]; exact Finset.union_subset_union_left hD)
      (hm Finset.subset_union_left hK)
    rw [CTm9BA.den_wkG, at_wk_fun] at h1
    exact hf ((postSupp_at L γ).mono hD) (supports_mono hD (r.supports_den γ))
      Finset.subset_union_left hK h1

end SafeRel

end Ref

end SSA
