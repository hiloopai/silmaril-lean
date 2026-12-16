module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSem.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSem.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

theorem proof_monotone_sumPostD16 {X Y : Type} {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} (hQ : Monotone Q) (hJ : Monotone J) :
    Monotone fun D => sumPost (Q D) (J D) := fun D₁ D₂ h y hy => by
  obtain ⟨z, p⟩ := y
  cases z with
  | inl a => exact hQ h hy
  | inr b => exact hJ h hy

namespace EqSemD16

variable (E : EqSemD16 T) {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem proof_post {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (hQ : Monotone Q) (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (h : E.Rel Q (fun _ => ∅) D c c' p)
    (hQQ : ∀ D' x p', D ⊆ D' → (x, p') ∈ Q D' → supp p' ⊆ D' ∧ (x, p') ∈ Q' D') :
    E.Rel Q' Sp D c c' p := by
  have h1 := E.bind (sd := ∅) (d := Tree.ret) (d' := Tree.ret) hQ hQ' hSp
    (fun π _ x => Tree.smul_ret π x) (fun π _ x => Tree.smul_ret π x) (Finset.empty_subset D) hp h
    fun D' x p' hDD hx hm =>
      E.refl hQ' hSp (hQQ D' x p' hDD hm).1 (Machine.safeD_retRev hx (hQQ D' x p' hDD hm).2)
  rwa [Tree.bind_ret, Tree.bind_ret] at h1

theorem proof_bindN {Q₀ : Set (X × Part 𝔸 W T.Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D sd : Finset 𝔸} {c c' : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part 𝔸 W T.Fml} (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hp : supp p ⊆ D) (hc : E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → supp x ⊆ D' → supp p' ⊆ D' → (x, p') ∈ Q₀ →
      E.Rel Q' Sp D' (d x) (d' x) p') :
    E.Rel Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  E.bind (monotone_namesPostD16 Q₀) hQ' hSp hd hd' hsd hp hc fun D' x p' hDD hx hm =>
    hk D' x p' hDD (supp_of_supports_ret hx) hm.2 hm.1

end EqSemD16

variable {Γ : Ctx S}

section Laws

variable (E : EqSemD16 T) {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem RelAtD16.proof_trans {E : EqSemD16 T} {γ : I.env Γ} {D : Finset 𝔸} {c c' c'' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAtD16 E L γ D c c' q) (h' : RelAtD16 E L γ D c' c'' q) :
    RelAtD16 E L γ D c c'' q :=
  E.trans h h'

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem RelAtD16.proof_refl {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) (h : SafeAtD16 L γ D c q) : RelAtD16 E L γ D c c q :=
  E.refl (monotone_namesPostD16 _) monotone_const hq (h.names hE hW1 hD hq)

omit hE hW1 in
theorem RelAtD16.proof_bind {M : LTyRD16 T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab k)}
    {d d' : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hd' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d') (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : RelAtD16 E M γ D c c' q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → RelAtD16 E L γ D' (d x) (d' x) q') :
    RelAtD16 E L γ D (Tree.bind c d) (Tree.bind c' d') q := by
  refine E.proof_bindN (monotone_namesPostD16 _) monotone_const hd hd' hD hq hc
    fun D' x p' hDD hx hp' hm => ?_
  obtain ⟨O, hO⟩ := hm
  have := hk x (p', q.2.set O) hO D' (Finset.union_subset (hD.trans hDD) hx) hp'
  unfold RelAtD16 at this
  rwa [postD_setD16] at this

omit hE hW1 in
theorem RelAtD16.proof_forget {γ : I.env Γ} {D s : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hD : supp γ ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D) (h : RelAtD16 E L γ (D ∪ s) c c' q) :
    RelAtD16 E L γ D c c' q :=
  E.forget (supports_mono hD (supports_postDD16 L γ q.2)) hc hc' hq
    (E.proof_post (monotone_namesPostD16 _) monotone_const monotone_const
      (hq.trans Finset.subset_union_left) h fun _ _ _ _ hm => ⟨hm.2, hm.1⟩)

omit hE in
theorem RelAtD16.proof_frame {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (hqf : supp qf.1 ⊆ D) (h : RelAtD16 E L γ D c c' q)
    {F : CAssnD16 T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    RelAtD16 E (L.star F) γ D c c' qf := by
  have hsup : supp (𝔸 := 𝔸) qf.1 = supp q.1 ∪ supp f.1 := part_W1 hW1 _ _ _ hj.1
  refine E.proof_post (monotone_framePostDD16 (monotone_namesPostD16 _) f.1) (monotone_namesPostD16 _)
    monotone_const hqf (E.frame (monotone_namesPostD16 _) hqf h hj.1) fun D' x p' hDD hy => ?_
  obtain ⟨p, hp, ⟨O, hO⟩, hpD⟩ := hy
  have hp' : supp (𝔸 := 𝔸) p' ⊆ D' := by
    rw [part_W1 hW1 _ _ _ hp]
    exact Finset.union_subset hpD
      ((Finset.subset_union_right.trans (Finset.subset_of_eq hsup.symm)).trans (hqf.trans hDD))
  refine ⟨hp', ?_, hp'⟩
  show ∃ O', _ ∈ (L.star F).at γ x
  simp only [LTyRD16.at_star]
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

end Laws

section Rules

variable {E : EqSemD16 T} {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem CEqLabD16.proof_pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t t' : CTmD16 T Γ l (.lab k)} {s s' : CTmD16 T Γ l (.lab k')} (ht : CEqLabD16 E L t t' M₁)
    (hs : CEqLabD16 E L s s' M₂) : CEqLabD16 E L (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  fun γ e q hq D hD hqD => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht γ e q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs γ e q hq D (by rw [← e1]; exact hD) hqD

theorem CEqLabD16.proof_lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r r' : CTmD16 T (A :: Γ) l .reg} (φ : Fx)
    (h : CEqRegD16 E L.wk r r' P) : CEqLabD16 E L (.lam r) (.lam r') (.arr A P φ) :=
  fun γ a q hq D hD hqD => by
    have := h (γ, a) q hq D (by rw [supp_consD16]; exact hD) hqD
    unfold RelAtD16 at this ⊢
    rwa [postD_wkD16] at this

theorem CEqRegD16.proof_app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t t' : CTmD16 T Γ l (.lab (.arr A))} (h : CEqLabD16 E L t t' (.arr A P φ))
    (v : Tm S .pure Γ A) : CEqRegD16 E L (.app t v) (.app t' v) (P.subst v) :=
  fun γ q hq D hD hqD => by
    have hq' : q ∈ P.sat (γ, T.parts.val v γ) := hq
    rw [T.val_eq] at hq'
    exact h γ (I.val v γ) q hq' D (Finset.union_subset hD ((supp_valD16 v γ).trans hD)) hqD

theorem CEqRegD16.proof_let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ A}
    {r r' : CTmD16 T (A :: Γ) l .reg} (h : CEqRegD16 E L.wk r r' (P.wk.and (AssnD16.eqTop v))) :
    CEqRegD16 E L (.let_ v r) (.let_ v r') P := fun γ q hq D hD hqD => by
  have := h (γ, I.val v γ) q ⟨hq, (T.val_eq v γ).symm⟩ D (by rw [supp_cons_valD16]; exact hD) hqD
  unfold RelAtD16 at this ⊢
  rwa [postD_wkD16] at this

theorem CEqRegD16.proof_letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r r' : CTmD16 T (B :: A :: Γ) l .reg}
    (h : CEqRegD16 E L.wk.wk r r' (P.wk.wk.and (AssnD16.pairTop v))) :
    CEqRegD16 E L (.letpair v r) (.letpair v r') P := fun γ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v γ).1 ∪ supp (I.val v γ).2 := by
      have := supp_consD16 (Γ := A :: Γ) (A := B) ((γ, (I.val v γ).1) : I.env (A :: Γ))
        (I.val v γ).2
      rw [supp_consD16] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v γ).1 ∪ supp (I.val v γ).2 = supp (I.val v γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_valD16 v γ)
  have := h ((γ, (I.val v γ).1), (I.val v γ).2) q ⟨hq, T.val_eq v γ⟩ D (by rw [e1]; exact hD) hqD
  unfold RelAtD16 at this ⊢
  rwa [postD_wkD16, postD_wkD16] at this

theorem CEqRegD16.proof_case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ r₁' : CTmD16 T (A :: Γ) l .reg} {r₂ r₂' : CTmD16 T (B :: Γ) l .reg}
    (h₁ : CEqRegD16 E L.wk r₁ r₁' (P.wk.and (AssnD16.inlTop v)))
    (h₂ : CEqRegD16 E L.wk r₂ r₂' (P.wk.and (AssnD16.inrTop v))) :
    CEqRegD16 E L (.case v r₁ r₂) (.case v r₁' r₂') P := fun γ q hq D hD hqD => by
  have hs := supp_valD16 v γ
  unfold RelAtD16
  simp only [CTmD16.den]
  cases hv : I.val v γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ (γ, a) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
      (by rw [supp_consD16]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold RelAtD16 at this
    rwa [postD_wkD16] at this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ (γ, b) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
      (by rw [supp_consD16]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold RelAtD16 at this
    rwa [postD_wkD16] at this

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

omit hE in
theorem CEqLabD16.proof_frame {M : LTyRD16 T.parts Γ k} {t t' : CTmD16 T Γ l (.lab k)}
    (h : CEqLabD16 E L t t' M) (F : CAssnD16 T Γ) : CEqLabD16 E (L.star F) t t' (M.star F) :=
  fun γ e q hq D hD hqD => by
    rw [LTyRD16.at_star] at hq
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact RelAtD16.proof_frame E hW1 hqD (h γ e q₁ hq₁ D hD ((supp_left_of_joinD16 hW1 hj).trans hqD)) hf hj

omit hE hW1 in
theorem CEqRegD16.proof_ex {A : S.Ty} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T (A :: Γ)}
    (h : CEqRegD16 E L.wk r.wk r'.wk P) : CEqRegD16 E L r r' P.ex := fun γ q hq D hD hqD => by
  obtain ⟨a, ha⟩ := hq
  have h1 := h (γ, a) q ha (D ∪ supp a)
    (by rw [supp_consD16]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left)
  unfold RelAtD16 at h1
  rw [CTmD16.den_wk, CTmD16.den_wk, postD_wkD16] at h1
  exact RelAtD16.proof_forget E hD (supports_mono hD (r.supports_den γ))
    (supports_mono hD (r'.supports_den γ)) hqD h1

omit hE hW1 in
theorem CEqLabD16.proof_fix {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'} {s s' : CTmD16 T Γ l (.lab k)}
    {t t' : CTmD16 T Γ (.prod k k') (.lab k')} (hs : CEqLabD16 E L s s' K)
    (ht : CEqLabD16 E (.prod K M) t t' M) : CEqLabD16 E L (.fix s t) (.fix s' t') M :=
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
      refine E.proof_post (monotone_namesPostD16 _)
        (proof_monotone_sumPostD16 (monotone_namesPostD16 _) (monotone_namesPostD16 _)) monotone_const hp h1
        fun D'' y p' _ hy => ⟨hy.2, ?_⟩
      obtain ⟨⟨O', hO'⟩, hy2⟩ := hy
      rw [Obs.set_set] at hO'
      cases y with
      | inl a => exact ⟨⟨O', hO'⟩, hy2⟩
      | inr b => exact ⟨⟨O', hO'⟩, hy2⟩
    -- then the label terms `s` and `s'`
    refine E.proof_bindN (monotone_namesPostD16 _) monotone_const (s.funSupports_den γ)
      (s'.funSupports_den γ) hsub hqD hloop fun D' x p' hDD hx hp' hm => ?_
    obtain ⟨O, hO⟩ := hm
    have := hs γ x (p', q.2.set O) hO D' (Finset.union_subset (hsub.trans hDD) hx) hp'
    unfold RelAtD16 at this
    rwa [postD_setD16] at this

theorem CEqLabD16.proof_fixUnique {O : S.Ty} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'}
    {s : CTmD16 T Γ l (.lab k)} {t : CTmD16 T Γ (.prod k k') (.lab k')} {u : CTmD16 T Γ l (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLabD16 L s K) (ht : CValidLabD16 (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : CEqLabD16 E L u (t.ssubst (.pair s u)) M.ex) : CEqLabD16 E L u (.fix s t) M.ex := by
  have key : ∀ n : T.parts.ty O, ∀ (γ : I.env Γ) (e : I.lab k'), ∀ q ∈ M.at (γ, n) e,
      ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
      RelAtD16 E L γ D (u.den γ e) ((CTmD16.fix s t).den γ e) q := by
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
    rw [CTmD16.den_ssubst_lab] at h1
    have h2 := ht (γ, n) e q hq (D ∪ supp n)
      (by
        rw [supp_consD16]
        intro b hb
        have := @hD b
        simp only [Finset.mem_union] at hb this ⊢
        tauto) hqDn
    rw [CTmD16.den_wk] at h2
    have h3 : RelAtD16 E L γ (D ∪ supp n) (Tree.bind (t.den γ e) ((CTmD16.pair s u).den γ))
        (Tree.bind (t.den γ e) ((CTmD16.pair s (.fix s t)).den γ)) q := by
      have h4 := h2.names hE hW1
        (by
          rw [supp_consD16]
          exact Finset.union_subset_union_left hsub) hqDn
      refine E.proof_bindN (monotone_namesPostD16 _) monotone_const
        ((CTmD16.pair s u).funSupports_den γ) ((CTmD16.pair s (.fix s t)).funSupports_den γ)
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
        have := RelAtD16.proof_refl E hE hW1 hγD' hp' (hs γ a (p', q.2.set O') hO'' D'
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
    have h5 : RelAtD16 E L γ (D ∪ supp n) (u.den γ e) ((CTmD16.fix s t).den γ e) q := by
      refine RelAtD16.proof_trans h1 ?_
      rw [CTmD16.den_fix_beta, CTmD16.den_ssubst_lab]
      exact h3
    exact RelAtD16.proof_forget E hsub (supports_mono hD ((u.funSupports_den γ).apply e))
      (supports_mono hD (((CTmD16.fix s t).funSupports_den γ).apply e)) hqD h5
  intro γ e q hq D hD hqD
  rw [LTyRD16.at_ex] at hq
  obtain ⟨n, hn⟩ := hq
  exact key n γ e q hn D hD hqD

omit hE hW1 in
theorem CTmD16.proof_den_retVar {A : S.Ty} (δ : I.env (A :: Γ)) :
    (CTmD16.retVar T Γ A).den δ = Tree.ret δ.2 := by
  show Tree.ret (I.val (.var .z) δ) = _
  rw [show δ = (δ.1, δ.2) from rfl, val_var_zD16]

omit hE hW1 in
theorem CValidRegD16.proof_retVar {A : S.Ty} (P' : CAssnD16 T (A :: Γ)) (φ : Fx) :
    CValidRegD16 (LTyRD16.arr A P' φ).wk (CTmD16.retVar T Γ A) P' := fun δ q hq D hD _ => by
  obtain ⟨O, hO⟩ := q.2.exists_set
  have hD' : supp (𝔸 := 𝔸) δ.2 ⊆ D := by
    have := supp_consD16 δ.1 δ.2
    exact (Finset.subset_union_right.trans (Finset.subset_of_eq this.symm)).trans hD
  unfold SafeAtD16
  rw [CTmD16.proof_den_retVar]
  refine Machine.safeD_retRev (supports_ret_of hD') ⟨O, ?_⟩
  show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ (LTyRD16.arr A P' φ).wk.at δ δ.2
  rw [hO, LTyRD16.at_wk]
  exact hq

omit hE hW1 in
theorem CValidRegD16.proof_retUnit (P' : CAssnD16 T Γ) (φ : Fx) :
    CValidRegD16 (LTyRD16.arr .unit (P'.wk (A := .unit)) φ) (CTmD16.retUnit T Γ) P' :=
  fun γ q hq D _ _ => by
    obtain ⟨O, hO⟩ := q.2.exists_set
    refine Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) ⟨O, ?_⟩
    · show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ P'.sat γ
      rw [hO]
      exact hq

omit hE hW1 in
theorem proof_bind_retVarD16 {X Y : Type} {A : S.Ty} (c : T.Tr X) (j : X → I.ty A) (γ : I.env Γ)
    (d : I.ty A → T.Tr Y) :
    Tree.bind (Tree.bind c fun x => (CTmD16.retVar T Γ A).den (γ, j x)) d =
      Tree.bind c fun x => d (j x) := by
  rw [Tree.bind_assoc]
  congr 1
  funext x
  rw [CTmD16.proof_den_retVar, Tree.ret_bind]

omit hE hW1 in
theorem proof_bind_retUnitD16 {X Y : Type} (c : T.Tr X) (γ : I.env Γ) (d : T.Tr Y) :
    Tree.bind (Tree.bind c fun _ => (CTmD16.retUnit T Γ).den γ) (fun _ => d) =
      Tree.bind c fun _ => d := by
  rw [Tree.bind_assoc]
  congr 1
  funext x
  exact Tree.ret_bind _ _

theorem CEqRegD16.proof_seq {A : S.Ty} {P' : CAssnD16 T (A :: Γ)} {P : CAssnD16 T Γ} {φ : Fx}
    {s s' : CTmD16 T Γ l .reg} {s₀ : CTmD16 T Γ (.arr A) .reg} {r r' : CTmD16 T (A :: Γ) l .reg}
    (h₀ : CValidRegD16 (.arr A P' φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun a => r'.den (γ, a))
    (hr : CEqRegD16 E L.wk r r' P') : CEqRegD16 E L s s' P := fun γ q hq D hD hqD => by
  rw [hs, hs']
  refine RelAtD16.proof_bind E ((CTmD16.lam r).funSupports_den γ) ((CTmD16.lam r').funSupports_den γ) hD hqD
    (RelAtD16.proof_refl E hE hW1 hD hqD (h₀ γ q hq D hD hqD)) fun x q' hq' D' hD' hqD' => ?_
  have := hr (γ, x) q' hq' D' (by rw [supp_consD16]; exact hD') hqD'
  unfold RelAtD16 at this ⊢
  rwa [postD_wkD16] at this

theorem CEqRegD16.proof_seqU {P' P : CAssnD16 T Γ} {φ : Fx} {s s' : CTmD16 T Γ l .reg}
    {s₀ : CTmD16 T Γ (.arr .unit) .reg} {r r' : CTmD16 T Γ l .reg}
    (h₀ : CValidRegD16 (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun _ => r.den γ)
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun _ => r'.den γ)
    (hr : CEqRegD16 E L r r' P') : CEqRegD16 E L s s' P := fun γ q hq D hD hqD => by
  rw [hs, hs']
  exact RelAtD16.proof_bind E (fun π hπ _ => r.supports_den γ π hπ) (fun π hπ _ => r'.supports_den γ π hπ)
    hD hqD (RelAtD16.proof_refl E hE hW1 hD hqD (h₀ γ q hq D hD hqD))
    fun x q' hq' D' hD' hqD' => hr γ q' hq' D' (Finset.subset_union_left.trans hD') hqD'

end Rules

end Ref

end SSA
