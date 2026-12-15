module

public import Silmaril.SSA.Krishnaswami.Conc.Valid.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem SafeAt.proof_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (h : SafeAt L γ D c q)
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeD T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D c q.1 :=
  Machine.SafeD.conseq
    (Machine.SafeD.names (Model.mt_equivariant hE) hW1 T.sem_smul
      (supports_mono hD (supports_postD L γ q.2)) (supports_emptyParts _) h.supports hq h)
    (fun _ => subset_rfl) fun _ _ hy => hy.1

theorem SafeAt.proof_bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : SafeAt M γ D c q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → SafeAt L γ D' (d x) q') :
    SafeAt L γ D (Tree.bind c d) q := by
  refine Machine.SafeD.bind hd hD (hc.proof_names hE hW1 hD hq) fun D' x p' hDD hx hm => ?_
  obtain ⟨⟨O, hO⟩, hp'⟩ := hm
  have := hk x (p', q.2.set O) hO D'
    (Finset.union_subset (hD.trans hDD) (supp_of_supports_ret hx)) hp'
  unfold SafeAt at this
  rwa [postD_set] at this

theorem SafeAt.proof_frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : SafeAt L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    SafeAt (L.star F) γ D c qf := by
  refine Machine.SafeD.conseq (Machine.SafeD.frame h (f := f.1) (pf := qf.1) hj.1)
    (fun _ y hy => ?_) (fun _ y hy => ?_)
  · obtain ⟨p, hp, O, hO⟩ := hy
    show ∃ O', _ ∈ (L.star F).at γ y.1
    simp only [LTyR.at_star]
    rcases Obs.join_iff.1 hj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨O', hO'⟩ := f.2.exists_set
      refine ⟨O', (p, q.2.set O), f, hO, hf, hp, ?_⟩
      show Join (q.2.set O) f.2 (qf.2.set O')
      rw [h1, h2, hO']
      exact Obs.join_none_left _
    · refine ⟨O, (p, q.2.set O), f, hO, hf, hp, ?_⟩
      show Join (q.2.set O) f.2 (qf.2.set O)
      rw [h1, h2]
      exact Obs.join_none_right _
  · obtain ⟨p, -, hp⟩ := hy
    exact hp

theorem proof_supp_left_of_join (hW1 : NomSepAlg.W1 𝔸 W) {q f qf : LPart 𝔸 W T.Fml}
    (hj : Join q f qf) : supp (𝔸 := 𝔸) q.1 ⊆ supp qf.1 := by
  rw [part_W1 hW1 _ _ _ hj.1]
  exact Finset.subset_union_left

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem CValidLab.proof_stoup (L : LTyR T.parts Γ l) : CValidLab L .stoup L := fun γ e q hq D hD _ => by
  obtain ⟨O, hO⟩ := q.2.exists_set
  refine Machine.safeD_ret (supports_ret_of (Finset.subset_union_right.trans hD)) ⟨O, ?_⟩
  show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ e
  rw [hO]
  exact hq

theorem CValidLab.proof_pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : CValidLab L t M₁)
    (hs : CValidLab L s M₂) : CValidLab L (.pair t s) (.prod M₁ M₂) := fun γ e q hq D hD hqD => by
  cases e with
  | inl e =>
    have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
    exact ht γ e q hq D (by rw [← e1]; exact hD) hqD
  | inr e =>
    have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
    exact hs γ e q hq D (by rw [← e1]; exact hD) hqD

theorem CValidLab.proof_lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (φ : Fx)
    (h : CValidReg L.wk r P) : CValidLab L (.lam r) (.arr A P φ) := fun γ a q hq D hD hqD => by
  have := h (γ, a) q hq D (by rw [supp_cons]; exact hD) hqD
  unfold SafeAt at this ⊢
  rwa [postD_wk] at this

theorem CValidLab.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLab L t M) (F : CAssn T Γ) :
    CValidLab (L.star F) t (M.star F) := fun γ e q hq D hD hqD => by
  rw [LTyR.at_star] at hq
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact (h γ e q₁ hq₁ D hD ((proof_supp_left_of_join hW1 hj).trans hqD)).proof_frame hf hj

theorem CValidLab.proof_fix (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) : CValidLab L (.fix s t) M := fun γ e q hq D hD hqD => by
  have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
  obtain ⟨O₀, hO₀⟩ := q.2.exists_set
  -- the loop, for the postcondition of `K` with the names of the part known
  have hloop : I.Mt.SafeD T.sem (Machine.namesPost (postD K γ q.2)) (fun _ => ∅) D
      (Tree.dagger (t.den γ) e) q.1 := by
    refine Machine.SafeD.dagger (t.funSupports_den γ) (J := Machine.namesPost (postD M γ q.2))
      (fun D' x p hsc hx hm => ?_) hsub (supports_ret_of (Finset.subset_union_right.trans hD))
      ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
    obtain ⟨⟨O, hO⟩, hp⟩ := hm
    have h1 := ht γ x (p, q.2.set O) hO D' (Finset.union_subset hsc (supp_of_supports_ret hx)) hp
    refine Machine.SafeD.conseq (h1.proof_names hE hW1 hsc hp) (fun D'' y hy => ?_) fun _ => subset_rfl
    obtain ⟨⟨O', hO'⟩, hy2⟩ := hy
    rw [Obs.set_set] at hO'
    obtain ⟨z, p'⟩ := y
    cases z with
    | inl a => exact ⟨⟨O', hO'⟩, hy2⟩
    | inr b => exact ⟨⟨O', hO'⟩, hy2⟩
  -- then the label term `s`
  refine Machine.SafeD.bind (s.funSupports_den γ) hsub hloop fun D' x p' hDD hx hm => ?_
  obtain ⟨⟨O, hO⟩, hp'⟩ := hm
  have := hs γ x (p', q.2.set O) hO D'
    (Finset.union_subset (hsub.trans hDD) (supp_of_supports_ret hx)) hp'
  unfold SafeAt at this
  rwa [postD_set] at this

theorem CValidReg.proof_app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : CValidLab L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CValidReg L (.app t v) (P.subst v) := fun γ q hq D hD hqD => by
  have hq' : q ∈ P.sat (γ, T.parts.val v γ) := hq
  rw [T.val_eq] at hq'
  exact h γ (I.val v γ) q hq' D (Finset.union_subset hD ((supp_val v γ).trans hD)) hqD

theorem CValidReg.proof_let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : CValidReg L.wk r (P.wk.and (Assn.eqTop v))) :
    CValidReg L (.let_ v r) P := fun γ q hq D hD hqD => by
  have := h (γ, I.val v γ) q ⟨hq, (T.val_eq v γ).symm⟩ D (by rw [supp_cons_val]; exact hD) hqD
  unfold SafeAt at this ⊢
  rwa [postD_wk] at this

theorem CValidReg.proof_letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CValidReg L.wk.wk r (P.wk.wk.and (Assn.pairTop v))) :
    CValidReg L (.letpair v r) P := fun γ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v γ).1 ∪ supp (I.val v γ).2 := by
      have := supp_cons (Γ := A :: Γ) (A := B) ((γ, (I.val v γ).1) : I.env (A :: Γ))
        (I.val v γ).2
      rw [supp_cons] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v γ).1 ∪ supp (I.val v γ).2 = supp (I.val v γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_val v γ)
  have := h ((γ, (I.val v γ).1), (I.val v γ).2) q ⟨hq, T.val_eq v γ⟩ D (by rw [e1]; exact hD) hqD
  unfold SafeAt at this ⊢
  rwa [postD_wk, postD_wk] at this

theorem CValidReg.proof_case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : CValidReg L.wk r₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : CValidReg L.wk r₂ (P.wk.and (Assn.inrTop v))) :
    CValidReg L (.case v r₁ r₂) P := fun γ q hq D hD hqD => by
  have hs := supp_val v γ
  unfold SafeAt
  simp only [CTm.den]
  cases hv : I.val v γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ (γ, a) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold SafeAt at this
    rwa [postD_wk] at this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ (γ, b) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold SafeAt at this
    rwa [postD_wk] at this

end Rules

end Ref

end SSA
