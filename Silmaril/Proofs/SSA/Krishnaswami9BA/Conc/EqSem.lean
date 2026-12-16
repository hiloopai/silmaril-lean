module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSem.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSem.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

variable {Γ : Ctx S} {ξ : Comp Γ}

section Rules

variable {E : EqSemD16 T} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem CEqLab9BA.proof_pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t t' : CTm9BA T Γ ξ l (.lab k)} {s s' : CTm9BA T Γ ξ l (.lab k')} (ht : CEqLab9BA E L t t' M₁)
    (hs : CEqLab9BA E L s s' M₂) : CEqLab9BA E L (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  fun γ e q hq D hD hqD => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht γ e q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs γ e q hq D (by rw [← e1]; exact hD) hqD

theorem CEqLab9BA.proof_lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r r' : CTm9BA T (A :: Γ) ξ.c l .reg} (φ : Fx)
    (h : CEqReg9BA E L.wk r r' P) : CEqLab9BA E L (.lam r) (.lam r') (.arr A P φ) :=
  fun γ a q hq D hD hqD => by
    have := h (γ, a) q hq D (by rw [supp_consD16]; exact hD) hqD
    unfold RelAtD16 at this ⊢
    rwa [postD_wkD16] at this

theorem CEqReg9BA.proof_app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t t' : CTm9BA T Γ ξ l (.lab (.arr A))} (h : CEqLab9BA E L t t' (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : CEqReg9BA E L (.app t v) (.app t' v) (P.subst v.lg) :=
  fun γ q hq D hD hqD => by
    have hq' : q ∈ P.sat (γ, T.parts.val v.lg γ) := hq
    rw [T.val_eq] at hq'
    exact h γ (I.val v.lg γ) q hq' D (Finset.union_subset hD ((supp_valD16 v.lg γ).trans hD)) hqD

theorem CEqReg9BA.proof_let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx A}
    {r r' : CTm9BA T (A :: Γ) ξ.c l .reg} (h : CEqReg9BA E L.wk r r' (P.wk.and (AssnD16.eqTop v.lg))) :
    CEqReg9BA E L (.let_ v r) (.let_ v r') P := fun γ q hq D hD hqD => by
  have := h (γ, I.val v.lg γ) q ⟨hq, (T.val_eq v.lg γ).symm⟩ D (by rw [supp_cons_valD16]; exact hD) hqD
  unfold RelAtD16 at this ⊢
  rwa [postD_wkD16] at this

theorem CEqReg9BA.proof_letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r r' : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEqReg9BA E L.wk.wk r r' (P.wk.wk.and (AssnD16.pairTop v.lg))) :
    CEqReg9BA E L (.letpair v r) (.letpair v r') P := fun γ q hq D hD hqD => by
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
  have := h ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) q ⟨hq, T.val_eq v.lg γ⟩ D
      (by rw [e1]; exact hD) hqD
  unfold RelAtD16 at this ⊢
  rwa [postD_wkD16, postD_wkD16] at this

theorem CEqReg9BA.proof_case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ r₁' : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ r₂' : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h₁ : CEqReg9BA E L.wk r₁ r₁' (P.wk.and (AssnD16.inlTop v.lg)))
    (h₂ : CEqReg9BA E L.wk r₂ r₂' (P.wk.and (AssnD16.inrTop v.lg))) :
    CEqReg9BA E L (.case v r₁ r₂) (.case v r₁' r₂') P := fun γ q hq D hD hqD => by
  have hs := supp_valD16 v.lg γ
  unfold RelAtD16
  simp only [CTm9BA.den]
  cases hv : I.val v.lg γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ (γ, a) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_consD16]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold RelAtD16 at this
    rwa [postD_wkD16] at this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ (γ, b) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_consD16]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold RelAtD16 at this
    rwa [postD_wkD16] at this

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

omit hE in
theorem CEqLab9BA.proof_frame {M : LTyRD16 T.parts Γ k} {t t' : CTm9BA T Γ ξ l (.lab k)}
    (h : CEqLab9BA E L t t' M) (F : CAssnD16 T Γ) : CEqLab9BA E (L.star F) t t' (M.star F) :=
  fun γ e q hq D hD hqD => by
    rw [LTyRD16.at_star] at hq
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact RelAtD16.frame E hW1 hqD (h γ e q₁ hq₁ D hD ((supp_left_of_joinD16 hW1 hj).trans hqD)) hf hj

omit hE hW1 in
theorem CEqReg9BA.proof_ex {A : S.Ty} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T (A :: Γ)}
    (h : CEqReg9BA E L.wk r.wkG r'.wkG P) : CEqReg9BA E L r r' P.ex := fun γ q hq D hD hqD => by
  obtain ⟨a, ha⟩ := hq
  have h1 := h (γ, a) q ha (D ∪ supp a)
    (by rw [supp_consD16]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left)
  unfold RelAtD16 at h1
  rw [CTm9BA.den_wkG, CTm9BA.den_wkG, postD_wkD16] at h1
  exact RelAtD16.forget E hD (supports_mono hD (r.supports_den γ))
    (supports_mono hD (r'.supports_den γ)) hqD h1

omit hE hW1 in
theorem CEqLab9BA.proof_fix {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'} {s s' : CTm9BA T Γ ξ l (.lab k)}
    {t t' : CTm9BA T Γ ξ (.prod k k') (.lab k')} (hs : CEqLab9BA E L s s' K)
    (ht : CEqLab9BA E (.prod K M) t t' M) : CEqLab9BA E L (.fix s t) (.fix s' t') M :=
  fun γ e q hq D hD hqD => by
    have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
    obtain ⟨O₀, hO₀⟩ := q.2.exists_set
    -- the loops, for the postcondition of `K`
    have hloop : E.Rel (Machine.namesPost (postDD16 K γ q.2)) (fun _ => ∅) D
        (Tree.dagger (t.den γ) e) (Tree.dagger (t'.den γ) e) q.1 := by
      refine E.dagger (J := Machine.namesPost (postDD16 M γ q.2)) (monotone_namesPostD16 _)
        (monotone_namesPostD16 _) (t.funSupports_den γ) (t'.funSupports_den γ)
        (fun D' x p hsc hx hm => ?_) hsub
        (supports_ret_of (Finset.subset_union_right.trans hD)) hqD
        ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
      obtain ⟨⟨O, hO⟩, hp⟩ := hm
      have h1 := ht γ x (p, q.2.set O) hO D' (Finset.union_subset hsc (supp_of_supports_ret hx)) hp
      refine E.post (monotone_namesPostD16 _)
        (monotone_sumPostD16 (monotone_namesPostD16 _) (monotone_namesPostD16 _)) monotone_const hp h1
        fun D'' y p' _ hy => ⟨hy.2, ?_⟩
      obtain ⟨⟨O', hO'⟩, hy2⟩ := hy
      rw [Obs.set_set] at hO'
      cases y with
      | inl a => exact ⟨⟨O', hO'⟩, hy2⟩
      | inr b => exact ⟨⟨O', hO'⟩, hy2⟩
    -- then the label terms `s` and `s'`
    refine E.bindN (monotone_namesPostD16 _) monotone_const (s.funSupports_den γ)
      (s'.funSupports_den γ) hsub hqD hloop fun D' x p' hDD hx hp' hm => ?_
    obtain ⟨O, hO⟩ := hm
    have := hs γ x (p', q.2.set O) hO D' (Finset.union_subset (hsub.trans hDD) hx) hp'
    unfold RelAtD16 at this
    rwa [postD_setD16] at this

theorem CEqLab9BA.proof_fixUnique {O : S.Ty} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'}
    {s : CTm9BA T Γ ξ l (.lab k)} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} {u : CTm9BA T Γ ξ l (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLab9BA L s K) (ht : CValidLab9BA (.prod K.wk (M.lower ρ hρ)) t.wkG M)
    (hu : CEqLab9BA E L u (t.ssubst (.pair s u)) M.ex) : CEqLab9BA E L u (.fix s t) M.ex := by
  have key : ∀ n : T.parts.ty O, ∀ (γ : I.env Γ) (e : I.lab k'), ∀ q ∈ M.at (γ, n) e,
      ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
      RelAtD16 E L γ D (u.den γ e) ((CTm9BA.fix s t).den γ e) q := by
    intro n
    induction n using hwf.induction with
    | _ n ih =>
    intro γ e q hq D hD hqD
    have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
    have hqex : q ∈ M.ex.at γ e := by
      rw [LTyRD16.at_ex]
      exact ⟨n, hq⟩
    -- with the names of `n` known
    have hDn : supp γ ∪ supp e ⊆ D ∪ supp n := hD.trans Finset.subset_union_left
    have hqDn : supp q.1 ⊆ D ∪ supp n := hqD.trans Finset.subset_union_left
    have h1 := hu γ e q hqex (D ∪ supp n) hDn hqDn
    rw [CTm9BA.den_ssubst_lab] at h1
    have h2 := ht (γ, n) e q hq (D ∪ supp n)
      (by
        rw [supp_consD16]
        intro b hb
        have := @hD b
        simp only [Finset.mem_union] at hb this ⊢
        tauto) hqDn
    rw [CTm9BA.den_wkG] at h2
    have h3 : RelAtD16 E L γ (D ∪ supp n) (Tree.bind (t.den γ e) ((CTm9BA.pair s u).den γ))
        (Tree.bind (t.den γ e) ((CTm9BA.pair s (.fix s t)).den γ)) q := by
      have h4 := h2.names hE hW1
        (by
          rw [supp_consD16]
          exact Finset.union_subset_union_left hsub) hqDn
      refine E.bindN (monotone_namesPostD16 _) monotone_const
        ((CTm9BA.pair s u).funSupports_den γ) ((CTm9BA.pair s (.fix s t)).funSupports_den γ)
        (hsub.trans Finset.subset_union_left) hqDn
        (E.refl (monotone_namesPostD16 _) monotone_const hqDn h4)
        fun D' x p' hDD hx hp' hm => ?_
      obtain ⟨O', hO'⟩ := hm
      have hγD' : supp γ ⊆ D' := hsub.trans (Finset.subset_union_left.trans hDD)
      cases x with
      | inl a =>
        have hO'' : ((p', q.2.set O') : LPart 𝔸 W T.Fml) ∈ K.at γ a := by
          have := hO'
          rwa [show (LTyRD16.prod K.wk (M.lower ρ hρ)).at ((γ, n) : I.env (O :: Γ)) (Sum.inl a) =
            (K.wk (A := O)).at (γ, n) a from rfl, LTyRD16.at_wk] at this
        have e1 : supp (𝔸 := 𝔸) (Sum.inl a : I.lab (.prod k k')) = supp a := supp_inl a
        have := RelAtD16.refl E hE hW1 hγD' hp' (hs γ a (p', q.2.set O') hO'' D'
          (Finset.union_subset hγD' (by rw [← e1]; exact hx)) hp')
        unfold RelAtD16 at this
        rwa [postD_setD16] at this
      | inr b =>
        have hO'' : ∃ m, ρ m n ∧ ((p', q.2.set O') : LPart 𝔸 W T.Fml) ∈ M.at (γ, m) b := by
          have := hO'
          rwa [show (LTyRD16.prod K.wk (M.lower ρ hρ)).at ((γ, n) : I.env (O :: Γ)) (Sum.inr b) =
            (M.lower ρ hρ).at (γ, n) b from rfl, LTyRD16.at_lower] at this
        obtain ⟨m, hm, hmem⟩ := hO''
        have e1 : supp (𝔸 := 𝔸) (Sum.inr b : I.lab (.prod k k')) = supp b := supp_inr b
        have := ih m hm γ b (p', q.2.set O') hmem D'
          (Finset.union_subset hγD' (by rw [← e1]; exact hx)) hp'
        unfold RelAtD16 at this
        rwa [postD_setD16] at this
    have h5 : RelAtD16 E L γ (D ∪ supp n) (u.den γ e) ((CTm9BA.fix s t).den γ e) q := by
      refine RelAtD16.trans h1 ?_
      rw [CTm9BA.den_fix_beta, CTm9BA.den_ssubst_lab]
      exact h3
    exact RelAtD16.forget E hsub (supports_mono hD ((u.funSupports_den γ).apply e))
      (supports_mono hD (((CTm9BA.fix s t).funSupports_den γ).apply e)) hqD h5
  intro γ e q hq D hD hqD
  rw [LTyRD16.at_ex] at hq
  obtain ⟨n, hn⟩ := hq
  exact key n γ e q hn D hD hqD

omit hE hW1 in
theorem CTm9BA.proof_den_retVar {A : S.Ty} (δ : I.env (A :: Γ)) :
    (CTm9BA.retVar T Γ ξ A).den δ = Tree.ret δ.2 := by
  show Tree.ret (I.val (.var .z) δ) = _
  rw [show δ = (δ.1, δ.2) from rfl, val_var_zD16]

omit hE hW1 in
theorem CValidReg9BA.proof_retVar {A : S.Ty} (P' : CAssnD16 T (A :: Γ)) (φ : Fx) :
    CValidReg9BA (LTyRD16.arr A P' φ).wk (CTm9BA.retVar T Γ ξ A) P' := fun δ q hq D hD _ => by
  obtain ⟨O, hO⟩ := q.2.exists_set
  have hD' : supp (𝔸 := 𝔸) δ.2 ⊆ D := by
    have := supp_consD16 δ.1 δ.2
    exact (Finset.subset_union_right.trans (Finset.subset_of_eq this.symm)).trans hD
  unfold SafeAtD16
  rw [CTm9BA.proof_den_retVar]
  refine Machine.safeD_retRev (supports_ret_of hD') ⟨O, ?_⟩
  show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ (LTyRD16.arr A P' φ).wk.at δ δ.2
  rw [hO, LTyRD16.at_wk]
  exact hq

omit hE hW1 in
theorem CValidReg9BA.proof_retUnit (P' : CAssnD16 T Γ) (φ : Fx) :
    CValidReg9BA (LTyRD16.arr .unit (P'.wk (A := .unit)) φ) (CTm9BA.retUnit T Γ ξ) P' :=
  fun γ q hq D _ _ => by
    obtain ⟨O, hO⟩ := q.2.exists_set
    refine Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) ⟨O, ?_⟩
    · show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ P'.sat γ
      rw [hO]
      exact hq

omit hE hW1 in
theorem proof_bind_retVar9BA {X Y : Type} {A : S.Ty} (c : T.Tr X) (j : X → I.ty A) (γ : I.env Γ)
    (d : I.ty A → T.Tr Y) :
    Tree.bind (Tree.bind c fun x => (CTm9BA.retVar T Γ ξ A).den (γ, j x)) d =
      Tree.bind c fun x => d (j x) := by
  rw [Tree.bind_assoc]
  congr 1
  funext x
  rw [CTm9BA.proof_den_retVar, Tree.ret_bind]

omit hE hW1 in
theorem proof_bind_retUnit9BA {X Y : Type} (c : T.Tr X) (γ : I.env Γ) (d : T.Tr Y) :
    Tree.bind (Tree.bind c fun _ => (CTm9BA.retUnit T Γ ξ).den γ) (fun _ => d) =
      Tree.bind c fun _ => d := by
  rw [Tree.bind_assoc]
  congr 1
  funext x
  exact Tree.ret_bind _ _

theorem CEqReg9BA.proof_seqT {A : S.Ty} {P' : CAssnD16 T (A :: Γ)} {P : CAssnD16 T Γ} {φ : Fx}
    {s s' : CTm9BA T Γ ξ l .reg} {c₀ : I.env Γ → T.Tr (I.ty A)} {ξ' : Comp (A :: Γ)}
    {r r' : CTm9BA T (A :: Γ) ξ' l .reg}
    (h₀ : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      SafeAtD16 (.arr A P' φ) γ D (c₀ γ) q)
    (hs : ∀ γ, s.den γ = Tree.bind (c₀ γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (c₀ γ) fun a => r'.den (γ, a))
    (hr : CEqReg9BA E L.wk r r' P') : CEqReg9BA E L s s' P := fun γ q hq D hD hqD => by
  rw [hs, hs']
  refine RelAtD16.bind E (r.funSupports_body γ) (r'.funSupports_body γ) hD hqD
    (RelAtD16.refl E hE hW1 hD hqD (h₀ γ q hq D hD hqD)) fun x q' hq' D' hD' hqD' => ?_
  have := hr (γ, x) q' hq' D' (by rw [supp_consD16]; exact hD') hqD'
  unfold RelAtD16 at this ⊢
  rwa [postD_wkD16] at this

theorem CEqReg9BA.proof_seqU {P' P : CAssnD16 T Γ} {φ : Fx} {s s' : CTm9BA T Γ ξ l .reg}
    {s₀ : CTm9BA T Γ ξ (.arr .unit) .reg} {r r' : CTm9BA T Γ ξ l .reg}
    (h₀ : CValidReg9BA (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun _ => r.den γ)
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun _ => r'.den γ)
    (hr : CEqReg9BA E L r r' P') : CEqReg9BA E L s s' P := fun γ q hq D hD hqD => by
  rw [hs, hs']
  exact RelAtD16.bind E (fun π hπ _ => r.supports_den γ π hπ) (fun π hπ _ => r'.supports_den γ π hπ)
    hD hqD (RelAtD16.refl E hE hW1 hD hqD (h₀ γ q hq D hD hqD))
    fun x q' hq' D' hD' hqD' => hr γ q' hq' D' (Finset.subset_union_left.trans hD') hqD'

end Rules

end Ref

end SSA
