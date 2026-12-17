module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqUnifRuns.lean
   Revision 952a19cc2f180390b1094bccffd6788e76e9a6da.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

section Rules

variable {E : EqSemRuns T} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem FixUnifProofs.exLab {A : S.Ty} {M : LTyR T.parts (A :: Γ) k}
    {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLabRuns E L.wk t.wkG t'.wkG M) : CEqLabRuns E L t t' M.ex := fun γ e q hq D hD hqD => by
  rw [LTyR.at_ex] at hq
  obtain ⟨a, ha⟩ := hq
  have h1 := h (γ, a) e q ha (D ∪ supp a)
    (by
      rw [supp_cons]
      intro b hb
      have := @hD b
      simp only [Finset.mem_union] at hb this ⊢
      tauto)
    (hqD.trans Finset.subset_union_left)
  unfold RelAtRuns at h1
  rw [CTm.den_wkG, CTm.den_wkG, postD_wk] at h1
  exact RelAtRuns.forget E (Finset.subset_union_left.trans hD)
    (supports_mono hD ((t.funSupports_den γ).apply e))
    (supports_mono hD ((t'.funSupports_den γ).apply e)) hqD h1

variable (hW1 : NomSepAlg.W1 𝔸 W)
include hW1

theorem FixUnifProofs.fixUnifOn
    {P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hU : E.UnifOn P) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
    {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ e, h.den γ e = Tree.ret (τ e)) → P (supp γ) (postD M γ o) τ)
    (hs : (scRuns T).ValidLab L s K)
    (ht : (scRuns T).ValidLab (.prod K M) t M) (ht' : (scRuns T).ValidLab (.prod K M') t' M')
    (hh : (scRuns T).ValidLab M' h M)
    (he : CEqLabRuns E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRuns E L (.fix s t) (h.ssubst (.fix s t')) M := fun γ e q hq D hD hqD => by
  obtain ⟨τ, hτ, hτs⟩ := hp.exists_map γ
  have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
  obtain ⟨O₀, hO₀⟩ := q.2.exists_set
  -- a postcondition of a product is the sum of the postconditions
  have hsum : ∀ {n : S.LTy} (N : LTyR T.parts Γ n) (O : Finset ℕ) (D' : Finset 𝔸)
      (y : I.lab k ⊕ I.lab n) (p' : Part 𝔸 W T.Fml),
      (y, p') ∈ Machine.namesPost (postD (LTyR.prod K N) γ (q.2.set O)) D' →
      (y, p') ∈ sumPost (Machine.namesPost (postD K γ q.2) D')
        (Machine.namesPost (postD N γ q.2) D') := by
    intro n N O D' y p' hy
    obtain ⟨⟨O', hO'⟩, hy2⟩ := hy
    rw [Obs.set_set] at hO'
    cases y with
    | inl a => exact ⟨⟨O', hO'⟩, hy2⟩
    | inr b => exact ⟨⟨O', hO'⟩, hy2⟩
  -- the loops, for the postcondition of `K`
  have hloop : E.Rel (Machine.namesPost (postD K γ q.2)) (fun _ => ∅) D
      (Tree.dagger (t.den γ) e) (Tree.dagger (t'.den γ) (τ e)) q.1 := by
    refine hU (J₀ := postD M γ q.2) (J₀' := postD M' γ q.2) (supports_postD K γ q.2)
      (supports_postD M γ q.2) (supports_postD M' γ q.2)
      (t.funSupports_den γ) (t'.funSupports_den γ) hτs ?_ (hk γ q.2 τ hτ) ?_ ?_ ?_ hsub
      (Machine.supports_ret_of_supp (Finset.subset_union_right.trans hD))
      ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
    · -- the typing of `h`, at a part with a start
      rintro x p ⟨O, hO⟩ hst
      have h1 := hh γ x (p, q.2.set O) hO (supp p ∪ (supp γ ∪ supp x)) Finset.subset_union_right
        Finset.subset_union_left
      have h1' : Pool.ValidRuns I.Mt T.sem (fun _ => postD M' γ (q.2.set O)) (fun _ => ∅)
          (supp p ∪ (supp γ ∪ supp x)) (Tree.ret (τ x)) p := by
        rw [← hτ]
        exact h1
      obtain ⟨-, -, h2⟩ := Pool.ValidRuns.ret_mem_of_hasStart hst.any h1'
      rw [postD_set] at h2
      exact h2
    · -- the typing of `t`
      intro D' x p hsc hx hm
      obtain ⟨⟨O, hO⟩, hpD⟩ := hm
      have h1 := (ht γ x (p, q.2.set O) hO D'
        (Finset.union_subset hsc (Machine.supported_ret_subset hx)) hpD).names hW1
      exact h1.conseq (fun D'' y hy => hsum M O D'' y.1 y.2 hy) fun _ => subset_rfl
    · -- the typing of `t'`
      intro D' z p hsc hz hm
      obtain ⟨⟨O, hO⟩, hpD⟩ := hm
      have h1 := (ht' γ z (p, q.2.set O) hO D'
        (Finset.union_subset hsc (Machine.supported_ret_subset hz)) hpD).names hW1
      exact h1.conseq (fun D'' y hy => hsum M' O D'' y.1 y.2 hy) fun _ => subset_rfl
    · -- the premise
      intro D' x p hsc hx hm
      obtain ⟨⟨O, hO⟩, hpD⟩ := hm
      have h1 := he γ x (p, q.2.set O) hO D'
        (Finset.union_subset hsc (Machine.supported_ret_subset hx)) hpD
      rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, hτ, Tree.ret_bind] at h1
      have e1 : (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup)) :
            CTm T Γ ξ (.prod k m') (.lab (.prod k m))).den γ =
          Sum.elim (fun y => Tree.ret (Sum.inl y)) fun x' => Tree.ret (Sum.inr (τ x')) := by
        funext y
        cases y with
        | inl a => rfl
        | inr b =>
          show (h.ssubst (.snd .stoup)).den γ b = _
          rw [CTm.den_ssubst_lab, hτ, Tree.ret_bind]
          rfl
      rw [e1] at h1
      exact E.post (monotone_namesPost _)
        (monotone_sumPost (monotone_namesPost _) (monotone_namesPost _)) monotone_const hpD h1
        fun D'' y p' _ hy => ⟨hy.2, hsum M' O D'' y p' hy⟩
  -- then the label term `s`
  have e2 : (h.ssubst (.fix s t')).den γ e =
      Tree.bind (Tree.dagger (t'.den γ) (τ e)) (s.den γ) := by
    rw [CTm.den_ssubst_lab, hτ, Tree.ret_bind]
    rfl
  unfold RelAtRuns
  rw [e2]
  refine E.bindN (monotone_namesPost _) monotone_const (s.funSupports_den γ)
    (s.funSupports_den γ) hsub hqD hloop fun D' x p' hDD hx hp' hm => ?_
  obtain ⟨O, hO⟩ := hm
  have h0 : ValidAtRuns L γ D' (s.den γ x) (p', q.2.set O) :=
    hs γ x (p', q.2.set O) hO D' (Finset.union_subset (hsub.trans hDD) hx) hp'
  unfold ValidAtRuns at h0
  rw [postD_set] at h0
  exact E.refl (monotone_namesPost _) monotone_const hp' (h0.names hW1)

end Rules

end SSA.Designated.Ref
