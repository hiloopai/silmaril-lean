module

public import Silmaril.SSA.RunCong.EqSemRunsRules.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSemRunsRules.lean
   Revision dd6c851bb38845ae472ca052188a7c475d60ca92.
   See docs/ssa/ssa-v2/comparisons/eqsem-runs-rules.md. -/

public section
namespace SSA.Designated.Ref
open _root_.SSA.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

section EqSemRuns

variable (E : EqSemRuns T) {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem RuleProofs.EqSemRuns.post {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (hQ : Monotone Q) (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (h : E.Rel Q (fun _ => ∅) D c c' p)
    (hQQ : ∀ D' x p', D ⊆ D' → (x, p') ∈ Q D' → supp p' ⊆ D' ∧ (x, p') ∈ Q' D') :
    E.Rel Q' Sp D c c' p := by
  have h1 := E.bind (sd := ∅) (d := Tree.ret) (d' := Tree.ret) hQ hQ' hSp
    (fun π _ x => Tree.smul_ret π x) (fun π _ x => Tree.smul_ret π x) (Finset.empty_subset D) hp h
    fun D' x p' hDD hx hm =>
      E.refl hQ' hSp (hQQ D' x p' hDD hm).1
        (Pool.ValidRuns.ret hx fun _ hD'' => hQ' hD'' (hQQ D' x p' hDD hm).2)
  rwa [Tree.bind_ret, Tree.bind_ret] at h1

theorem RuleProofs.EqSemRuns.bindN {Q₀ : Set (X × Part 𝔸 W T.Fml)}
    {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D sd : Finset 𝔸} {c c' : T.Tr X}
    {d d' : X → T.Tr Y} {p : Part 𝔸 W T.Fml} (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hp : supp p ⊆ D) (hc : E.Rel (Machine.namesPost Q₀) (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → supp x ⊆ D' → supp p' ⊆ D' → (x, p') ∈ Q₀ →
      E.Rel Q' Sp D' (d x) (d' x) p') :
    E.Rel Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  E.bind (monotone_namesPost Q₀) hQ' hSp hd hd' hsd hp hc fun D' x p' hDD hx hm =>
    hk D' x p' hDD (supp_of_supports_ret hx) hm.2 hm.1

end EqSemRuns

variable {Γ : Ctx S} {ξ : Comp Γ}

section Laws

variable (E : EqSemRuns T) {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem RuleProofs.RelAtRuns.trans {E : EqSemRuns T} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' c'' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : RelAtRuns E L γ D c c' q) (h' : RelAtRuns E L γ D c' c'' q) :
    RelAtRuns E L γ D c c'' q :=
  E.trans h h'

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

omit hE in
theorem RuleProofs.RelAtRuns.refl {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml}
    (hq : supp q.1 ⊆ D) (h : ValidAtRuns L γ D c q) : RelAtRuns E L γ D c c q :=
  E.refl (monotone_namesPost _) monotone_const hq (Pool.ValidRuns.names hW1 h)

omit hE hW1 in
theorem RuleProofs.RelAtRuns.bind {M : LTyR T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸}
    {c c' : T.Tr (I.lab k)}
    {d d' : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hd' : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d') (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : RelAtRuns E M γ D c c' q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → RelAtRuns E L γ D' (d x) (d' x) q') :
    RelAtRuns E L γ D (Tree.bind c d) (Tree.bind c' d') q := by
  refine RuleProofs.EqSemRuns.bindN E (monotone_namesPost _) monotone_const hd hd' hD hq hc
    fun D' x p' hDD hx hp' hm => ?_
  obtain ⟨O, hO⟩ := hm
  have := hk x (p', q.2.set O) hO D' (Finset.union_subset (hD.trans hDD) hx) hp'
  unfold RelAtRuns at this
  rwa [postD_set] at this

omit hE hW1 in
theorem RuleProofs.RelAtRuns.forget {γ : I.env Γ} {D s : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hD : supp γ ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hq : supp q.1 ⊆ D) (h : RelAtRuns E L γ (D ∪ s) c c' q) :
    RelAtRuns E L γ D c c' q :=
  E.forget (supports_mono hD (supports_postD L γ q.2)) hc hc' hq
    (RuleProofs.EqSemRuns.post E (monotone_namesPost _) monotone_const monotone_const
      (hq.trans Finset.subset_union_left) h fun _ _ _ _ hm => ⟨hm.2, hm.1⟩)

omit hE in
theorem RuleProofs.RelAtRuns.frame {γ : I.env Γ} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (hqf : supp qf.1 ⊆ D) (h : RelAtRuns E L γ D c c' q)
    {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    RelAtRuns E (L.star F) γ D c c' qf := by
  have hsup : supp (𝔸 := 𝔸) qf.1 = supp q.1 ∪ supp f.1 := part_W1 hW1 _ _ _ hj.1
  refine RuleProofs.EqSemRuns.post E (monotone_framePostD (monotone_namesPost _) f.1) (monotone_namesPost _)
    monotone_const hqf (E.frame (monotone_namesPost _) hqf h hj.1) fun D' x p' hDD hy => ?_
  obtain ⟨p, hp, ⟨O, hO⟩, hpD⟩ := hy
  have hp' : supp (𝔸 := 𝔸) p' ⊆ D' := by
    rw [part_W1 hW1 _ _ _ hp]
    exact Finset.union_subset hpD
      ((Finset.subset_union_right.trans (Finset.subset_of_eq hsup.symm)).trans (hqf.trans hDD))
  refine ⟨hp', ?_, hp'⟩
  show ∃ O', _ ∈ (L.star F).at γ x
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

end Laws

section Rules

variable {E : EqSemRuns T} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-! ### Both sides are valid -/

/-! ### Rules that need no field but `post` -/

/-! ### Congruence for the label formers with no tree of their own -/

theorem RuleProofs.CEqLabRuns.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t t' : CTm T Γ ξ l (.lab k)} {s s' : CTm T Γ ξ l (.lab k')} (ht : CEqLabRuns E L t t' M₁)
    (hs : CEqLabRuns E L s s' M₂) : CEqLabRuns E L (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  fun γ e q hq D hD hqD => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht γ e q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs γ e q hq D (by rw [← e1]; exact hD) hqD

theorem RuleProofs.CEqLabRuns.lam {A : S.Ty} {P : CAssn T (A :: Γ)}
    {r r' : CTm T (A :: Γ) ξ.c l .reg} (φ : Fx)
    (h : CEqRegRuns E L.wk r r' P) : CEqLabRuns E L (.lam r) (.lam r') (.arr A P φ) :=
  fun γ a q hq D hD hqD => by
    have := h (γ, a) q hq D (by rw [supp_cons]; exact hD) hqD
    unfold RelAtRuns at this ⊢
    rwa [postD_wk] at this

theorem RuleProofs.CEqRegRuns.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t t' : CTm T Γ ξ l (.lab (.arr A))} (h : CEqLabRuns E L t t' (.arr A P φ))
    (v : Tm S .pure ξ.ctx A) : CEqRegRuns E L (.app t v) (.app t' v) (P.subst v.lg) :=
  fun γ q hq D hD hqD => by
    have hq' : q ∈ P.sat (γ, T.parts.val v.lg γ) := hq
    rw [T.val_eq] at hq'
    exact h γ (I.val v.lg γ) q hq' D (Finset.union_subset hD ((supp_val v.lg γ).trans hD)) hqD

theorem RuleProofs.CEqRegRuns.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx A}
    {r r' : CTm T (A :: Γ) ξ.c l .reg} (h : CEqRegRuns E L.wk r r' (P.wk.and (Assn.eqTop v.lg))) :
    CEqRegRuns E L (.let_ v r) (.let_ v r') P := fun γ q hq D hD hqD => by
  have := h (γ, I.val v.lg γ) q ⟨hq, (T.val_eq v.lg γ).symm⟩ D (by rw [supp_cons_val]; exact hD) hqD
  unfold RelAtRuns at this ⊢
  rwa [postD_wk] at this

theorem RuleProofs.CEqRegRuns.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r r' : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEqRegRuns E L.wk.wk r r' (P.wk.wk.and (Assn.pairTop v.lg))) :
    CEqRegRuns E L (.letpair v r) (.letpair v r') P := fun γ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v.lg γ).1 ∪ supp (I.val v.lg γ).2 := by
      have := supp_cons (Γ := A :: Γ) (A := B) ((γ, (I.val v.lg γ).1) : I.env (A :: Γ))
        (I.val v.lg γ).2
      rw [supp_cons] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v.lg γ).1 ∪ supp (I.val v.lg γ).2 = supp (I.val v.lg γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_val v.lg γ)
  have := h ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) q ⟨hq, T.val_eq v.lg γ⟩ D
      (by rw [e1]; exact hD) hqD
  unfold RelAtRuns at this ⊢
  rwa [postD_wk, postD_wk] at this

theorem RuleProofs.CEqRegRuns.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r₁ r₁' : CTm T (A :: Γ) ξ.c l .reg} {r₂ r₂' : CTm T (B :: Γ) ξ.c l .reg}
    (h₁ : CEqRegRuns E L.wk r₁ r₁' (P.wk.and (Assn.inlTop v.lg)))
    (h₂ : CEqRegRuns E L.wk r₂ r₂' (P.wk.and (Assn.inrTop v.lg))) :
    CEqRegRuns E L (.case v r₁ r₂) (.case v r₁' r₂') P := fun γ q hq D hD hqD => by
  have hs := supp_val v.lg γ
  unfold RelAtRuns
  simp only [CTm.den]
  cases hv : I.val v.lg γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ (γ, a) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold RelAtRuns at this
    rwa [postD_wk] at this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ (γ, b) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold RelAtRuns at this
    rwa [postD_wk] at this

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

/-! ### Reflexivity, and two terms with the same trees -/

/-! ### Frame and `∃` -/

omit hE in
theorem RuleProofs.CEqLabRuns.frame {M : LTyR T.parts Γ k} {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLabRuns E L t t' M) (F : CAssn T Γ) : CEqLabRuns E (L.star F) t t' (M.star F) :=
  fun γ e q hq D hD hqD => by
    rw [LTyR.at_star] at hq
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact RuleProofs.RelAtRuns.frame E hW1 hqD (h γ e q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)) hf hj

omit hE hW1 in
theorem RuleProofs.CEqRegRuns.ex {A : S.Ty} {r r' : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)}
    (h : CEqRegRuns E L.wk r.wkG r'.wkG P) : CEqRegRuns E L r r' P.ex := fun γ q hq D hD hqD => by
  obtain ⟨a, ha⟩ := hq
  have h1 := h (γ, a) q ha (D ∪ supp a)
    (by rw [supp_cons]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left)
  unfold RelAtRuns at h1
  rw [CTm.den_wkG, CTm.den_wkG, postD_wk] at h1
  exact RuleProofs.RelAtRuns.forget E hD (supports_mono hD (r.supports_den γ))
    (supports_mono hD (r'.supports_den γ)) hqD h1

/-! ### Congruence for `stoup-let` and `fix` -/

omit hE hW1 in
theorem RuleProofs.CEqLabRuns.fix {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s s' : CTm T Γ ξ l (.lab k)}
    {t t' : CTm T Γ ξ (.prod k k') (.lab k')} (hs : CEqLabRuns E L s s' K)
    (ht : CEqLabRuns E (.prod K M) t t' M) : CEqLabRuns E L (.fix s t) (.fix s' t') M :=
  fun γ e q hq D hD hqD => by
    have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
    obtain ⟨O₀, hO₀⟩ := q.2.exists_set
    -- the loops, for the postcondition of `K`
    have hloop : E.Rel (Machine.namesPost (postD K γ q.2)) (fun _ => ∅) D
        (Tree.dagger (t.den γ) e) (Tree.dagger (t'.den γ) e) q.1 := by
      refine E.dagger (J := Machine.namesPost (postD M γ q.2)) (monotone_namesPost _)
        (monotone_namesPost _) (t.funSupports_den γ) (t'.funSupports_den γ)
        (fun D' x p hsc hx hm => ?_) hsub
        (Machine.supports_ret_of_supp (Finset.subset_union_right.trans hD)) hqD
        ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
      obtain ⟨⟨O, hO⟩, hp⟩ := hm
      have h1 := ht γ x (p, q.2.set O) hO D' (Finset.union_subset hsc
        (supp_of_supports_ret hx)) hp
      refine RuleProofs.EqSemRuns.post E (monotone_namesPost _)
        (monotone_sumPost (monotone_namesPost _) (monotone_namesPost _)) monotone_const hp h1
        fun D'' y p' _ hy => ⟨hy.2, ?_⟩
      obtain ⟨⟨O', hO'⟩, hy2⟩ := hy
      rw [Obs.set_set] at hO'
      cases y with
      | inl a => exact ⟨⟨O', hO'⟩, hy2⟩
      | inr b => exact ⟨⟨O', hO'⟩, hy2⟩
    -- then the label terms `s` and `s'`
    refine RuleProofs.EqSemRuns.bindN E (monotone_namesPost _) monotone_const (s.funSupports_den γ)
      (s'.funSupports_den γ) hsub hqD hloop fun D' x p' hDD hx hp' hm => ?_
    obtain ⟨O, hO⟩ := hm
    have := hs γ x (p', q.2.set O) hO D' (Finset.union_subset (hsub.trans hDD) hx) hp'
    unfold RelAtRuns at this
    rwa [postD_set] at this

omit hE in
theorem RuleProofs.CEqLabRuns.fixUnique {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} {u : CTm T Γ ξ l (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : (scRuns T).ValidLab L s K) (ht : (scRuns T).ValidLab (.prod K.wk (M.lower ρ hρ)) t.wkG M)
    (hu : CEqLabRuns E L u (t.ssubst (.pair s u)) M.ex) : CEqLabRuns E L u (.fix s t) M.ex := by
  have key : ∀ n : T.parts.ty O, ∀ (γ : I.env Γ) (e : I.lab k'), ∀ q ∈ M.at (γ, n) e,
      ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
      RelAtRuns E L γ D (u.den γ e) ((CTm.fix s t).den γ e) q := by
    intro n
    induction n using hwf.induction with
    | _ n ih =>
    intro γ e q hq D hD hqD
    have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
    have hqex : q ∈ M.ex.at γ e := by
      rw [LTyR.at_ex]
      exact ⟨n, hq⟩
    -- with the names of `n` known
    have hDn : supp γ ∪ supp e ⊆ D ∪ supp n := hD.trans Finset.subset_union_left
    have hqDn : supp q.1 ⊆ D ∪ supp n := hqD.trans Finset.subset_union_left
    have h1 := hu γ e q hqex (D ∪ supp n) hDn hqDn
    rw [CTm.den_ssubst_lab] at h1
    have h2 := ht (γ, n) e q hq (D ∪ supp n)
      (by
        rw [supp_cons]
        intro b hb
        have := @hD b
        simp only [Finset.mem_union] at hb this ⊢
        tauto) hqDn
    rw [CTm.den_wkG] at h2
    have h3 : RelAtRuns E L γ (D ∪ supp n) (Tree.bind (t.den γ e) ((CTm.pair s u).den γ))
        (Tree.bind (t.den γ e) ((CTm.pair s (.fix s t)).den γ)) q := by
      have h4 := Pool.ValidRuns.names hW1 h2
      refine RuleProofs.EqSemRuns.bindN E (monotone_namesPost _) monotone_const
        ((CTm.pair s u).funSupports_den γ) ((CTm.pair s (.fix s t)).funSupports_den γ)
        (hsub.trans Finset.subset_union_left) hqDn
        (E.refl (monotone_namesPost _) monotone_const hqDn h4)
        fun D' x p' hDD hx hp' hm => ?_
      obtain ⟨O', hO'⟩ := hm
      have hγD' : supp γ ⊆ D' := hsub.trans (Finset.subset_union_left.trans hDD)
      cases x with
      | inl a =>
        have hO'' : ((p', q.2.set O') : LPart 𝔸 W T.Fml) ∈ K.at γ a := by
          have := hO'
          rwa [show (LTyR.prod K.wk (M.lower ρ hρ)).at ((γ, n) : I.env (O :: Γ)) (Sum.inl a) =
            (K.wk (A := O)).at (γ, n) a from rfl, LTyR.at_wk] at this
        have e1 : supp (𝔸 := 𝔸) (Sum.inl a : I.lab (.prod k k')) = supp a := supp_inl a
        have := RuleProofs.RelAtRuns.refl E hW1 hp' (hs γ a (p', q.2.set O') hO'' D'
          (Finset.union_subset hγD' (by rw [← e1]; exact hx)) hp')
        unfold RelAtRuns at this
        rwa [postD_set] at this
      | inr b =>
        have hO'' : ∃ m, ρ m n ∧ ((p', q.2.set O') : LPart 𝔸 W T.Fml) ∈ M.at (γ, m) b := by
          have := hO'
          rwa [show (LTyR.prod K.wk (M.lower ρ hρ)).at ((γ, n) : I.env (O :: Γ)) (Sum.inr b) =
            (M.lower ρ hρ).at (γ, n) b from rfl, LTyR.at_lower] at this
        obtain ⟨m, hm, hmem⟩ := hO''
        have e1 : supp (𝔸 := 𝔸) (Sum.inr b : I.lab (.prod k k')) = supp b := supp_inr b
        have := ih m hm γ b (p', q.2.set O') hmem D'
          (Finset.union_subset hγD' (by rw [← e1]; exact hx)) hp'
        unfold RelAtRuns at this
        rwa [postD_set] at this
    have h5 : RelAtRuns E L γ (D ∪ supp n) (u.den γ e) ((CTm.fix s t).den γ e) q := by
      refine RuleProofs.RelAtRuns.trans h1 ?_
      rw [CTm.den_fix_beta, CTm.den_ssubst_lab]
      exact h3
    exact RuleProofs.RelAtRuns.forget E hsub (supports_mono hD ((u.funSupports_den γ).apply e))
      (supports_mono hD (((CTm.fix s t).funSupports_den γ).apply e)) hqD h5
  intro γ e q hq D hD hqD
  rw [LTyR.at_ex] at hq
  obtain ⟨n, hn⟩ := hq
  exact key n γ e q hn D hD hqD

/-! ### A former that is a node and then a continuation -/

omit hE hW1 in
theorem RuleProofs.validRegRuns_retVar {A : S.Ty} (P' : CAssn T (A :: Γ)) (φ : Fx) :
    (scRuns T).ValidReg (LTyR.arr A P' φ).wk (CTm.retVar T Γ ξ A) P' := fun δ q hq D hD _ => by
  obtain ⟨O, hO⟩ := q.2.exists_set
  have hD' : supp (𝔸 := 𝔸) δ.2 ⊆ D := by
    have := supp_cons δ.1 δ.2
    exact (Finset.subset_union_right.trans (Finset.subset_of_eq this.symm)).trans hD
  show ValidAtRuns _ _ _ _ _
  unfold ValidAtRuns
  rw [CTm.den_retVar]
  refine Pool.ValidRuns.ret (Machine.supports_ret_of_supp hD') fun _ _ => ⟨O, ?_⟩
  show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ (LTyR.arr A P' φ).wk.at δ δ.2
  rw [hO, LTyR.at_wk]
  exact hq

omit hE hW1 in
theorem RuleProofs.validRegRuns_retUnit (P' : CAssn T Γ) (φ : Fx) :
    (scRuns T).ValidReg (LTyR.arr .unit (P'.wk (A := .unit)) φ) (CTm.retUnit T Γ ξ) P' :=
  fun γ q hq D _ _ => by
    obtain ⟨O, hO⟩ := q.2.exists_set
    refine Pool.ValidRuns.ret (fun π _ => Tree.smul_ret π _) fun _ _ => ⟨O, ?_⟩
    · show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ P'.sat γ
      rw [hO]
      exact hq

omit hE in
theorem RuleProofs.CEqRegRuns.seqT {A : S.Ty} {P' : CAssn T (A :: Γ)} {P : CAssn T Γ} {φ : Fx}
    {s s' : CTm T Γ ξ l .reg} {c₀ : I.env Γ → T.Tr (I.ty A)} {ξ' : Comp (A :: Γ)}
    {r r' : CTm T (A :: Γ) ξ' l .reg}
    (h₀ : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      ValidAtRuns (.arr A P' φ) γ D (c₀ γ) q)
    (hs : ∀ γ, s.den γ = Tree.bind (c₀ γ) fun a => r.den (γ, a))
    (hs' : ∀ γ, s'.den γ = Tree.bind (c₀ γ) fun a => r'.den (γ, a))
    (hr : CEqRegRuns E L.wk r r' P') : CEqRegRuns E L s s' P := fun γ q hq D hD hqD => by
  rw [hs, hs']
  refine RuleProofs.RelAtRuns.bind E (r.funSupports_body γ) (r'.funSupports_body γ) hD hqD
    (RuleProofs.RelAtRuns.refl E hW1 hqD (h₀ γ q hq D hD hqD)) fun x q' hq' D' hD' hqD' => ?_
  have := hr (γ, x) q' hq' D' (by rw [supp_cons]; exact hD') hqD'
  unfold RelAtRuns at this ⊢
  rwa [postD_wk] at this

omit hE in
theorem RuleProofs.CEqRegRuns.seqU {P' P : CAssn T Γ} {φ : Fx} {s s' : CTm T Γ ξ l .reg}
    {s₀ : CTm T Γ ξ (.arr .unit) .reg} {r r' : CTm T Γ ξ l .reg}
    (h₀ : (scRuns T).ValidReg (.arr .unit (P'.wk (A := .unit)) φ) s₀ P)
    (hs : ∀ γ, s.den γ = Tree.bind (s₀.den γ) fun _ => r.den γ)
    (hs' : ∀ γ, s'.den γ = Tree.bind (s₀.den γ) fun _ => r'.den γ)
    (hr : CEqRegRuns E L r r' P') : CEqRegRuns E L s s' P := fun γ q hq D hD hqD => by
  rw [hs, hs']
  exact RuleProofs.RelAtRuns.bind E (fun π hπ _ => r.supports_den γ π hπ) (fun π hπ _ => r'.supports_den γ π hπ)
    hD hqD (RuleProofs.RelAtRuns.refl E hW1 hqD (h₀ γ q hq D hD hqD))
    fun x q' hq' D' hD' hqD' => hr γ q' hq' D' (Finset.subset_union_left.trans hD') hqD'

end Rules

end SSA.Designated.Ref
