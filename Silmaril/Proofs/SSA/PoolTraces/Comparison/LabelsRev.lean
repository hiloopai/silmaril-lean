module

public import Silmaril.SSA.PoolTraces.Comparison.Labels.Revised.Defs

/-! Lift the restricted pool theorem to label terms with revised safety.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnifEq.lean` at
`8d5fdbb09a099ed47c9c1ea9c8b8d451248764c4`. See `docs/ssa/guides/ssa-pool-comparison.md`. -/

@[expose] public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

theorem EqSemRev.Unif.proof_unifN {E : EqSemRev T} (hU : E.Unif) : E.UnifN :=
  fun hQ hJ hJ' hc hc' hτ hJJ _ hs hs' hle _ _ _ hsc hx hm =>
    hU hQ hJ hJ' hc hc' hτ hJJ hs hs' hle hsc hx hm

theorem EqSemRev.proof_pool_unifN (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSemRev.pool T hE hI hW1 hL).UnifN := by
  intro X Y Z _ _ _ Q₀ J₀ J₀' sc c c' τ _ hJs _ hc hc' hτ hJJ hN hs hs' hle D x p hsc hx hm
  have hu : ∀ {A : Type} [Nominal 𝔸 A] {K₀ : Set (A × Part 𝔸 W T.Fml)} {t : T.Tr (Y ⊕ A)} {D p},
      I.Mt.SafeDRev T.sem (fun D => sumPost (Machine.namesPost Q₀ D) (Machine.namesPost K₀ D))
        (fun _ => ∅) D t p →
      I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (Machine.namesPost K₀ D)) (fun _ => ∅) D t p :=
    fun h => h.conseq (fun _ y hy => by
      obtain ⟨y | x, p'⟩ := y
      · exact trivial
      · exact hy) fun _ => subset_rfl
  have H : Pool.UnifHypRev I.Mt T.sem (Machine.namesPost J₀) (Machine.namesPost J₀') sc c c' τ :=
    { hW := hW1
      hM := Model.mt_persAct hL hW1
      hE := Model.mt_equivariant hE
      hI := Model.mt_noInvent hI hW1
      hsem := T.sem_smul
      hJ := fun _ _ h _ he => ⟨he.1, he.2.trans h⟩
      hJ' := fun _ _ h _ he => ⟨he.1, he.2.trans h⟩
      hcs := hc
      hcs' := hc'
      hτs := hτ
      hc := fun D a p h1 h2 h3 => hu (hs D a p h1 h2 h3)
      hc' := fun D a p h1 h2 h3 => hu (hs' D a p h1 h2 h3)
      hτJ := fun _ a p h => ⟨hJJ a p h.1, h.2⟩ }
  have hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sc, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀ :=
    fun π hπ a p h => by
      have e := hJs π fun a ha => hπ a (Finset.mem_coe.1 ha)
      rw [← e]
      exact Set.smul_mem_smul_set h
  have hτx : Supports (↑D : Set 𝔸) (Tree.ret (τ x) : T.Tr Z) :=
    Pool.supports_ret_image hτ hsc hx
  exact ⟨Machine.SafeDRev.dagger hc hs hsc hx hm,
    Machine.SafeDRev.dagger hc' hs' hsc hτx ⟨hJJ x p hm.1, hm.2⟩,
    Pool.EquivRev.unif H hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2.2) hsc hx hm⟩

section Rules

variable {Γ : Ctx S} {l k m m' : S.LTy}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

theorem CEqLabRev.proof_fixUnifN {E : EqSemRev T} (hU : E.UnifN) {L : LTyR T.parts Γ l}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
    {s : CTm T Γ l (.lab k)} {h : CTm T Γ m' (.lab m)} {t : CTm T Γ (.prod k m) (.lab m)}
    {t' : CTm T Γ (.prod k m') (.lab m')} (hp : h.Pure) (hk : h.KeepsNames M)
    (hs : CValidLabRev L s K) (ht : CValidLabRev (.prod K M) t M)
    (ht' : CValidLabRev (.prod K M') t' M') (hh : CValidLabRev M' h M)
    (he : CEqLabRev E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRev E L (.fix s t) (h.ssubst (.fix s t')) M := fun γ e q hq D hD hqD => by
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
      (t.funSupports_den γ) (t'.funSupports_den γ) hτs ?_ ?_ ?_ ?_ ?_ hsub
      (supports_ret_of (Finset.subset_union_right.trans hD))
      ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
    · -- the typing of `h`
      rintro x p ⟨O, hO⟩
      have h1 := hh γ x (p, q.2.set O) hO (supp p ∪ (supp γ ∪ supp x)) Finset.subset_union_right
        Finset.subset_union_left
      unfold SafeAtRev at h1
      rw [hτ] at h1
      have h2 := h1.unfold.ret _ rfl
      rw [postD_set] at h2
      exact h2
    · -- `h` keeps the names
      rintro x p ⟨O, hO⟩
      exact hk γ x (τ x) (p, q.2.set O) hO (hτ x)
    · -- the typing of `t`
      intro D' x p hsc hx hm
      obtain ⟨⟨O, hO⟩, hpD⟩ := hm
      have h1 := (ht γ x (p, q.2.set O) hO D'
        (Finset.union_subset hsc (supp_of_supports_ret hx)) hpD).names hE hW1 hsc hpD
      exact h1.conseq (fun D'' y hy => hsum M O D'' y.1 y.2 hy) fun _ => subset_rfl
    · -- the typing of `t'`
      intro D' z p hsc hz hm
      obtain ⟨⟨O, hO⟩, hpD⟩ := hm
      have h1 := (ht' γ z (p, q.2.set O) hO D'
        (Finset.union_subset hsc (supp_of_supports_ret hz)) hpD).names hE hW1 hsc hpD
      exact h1.conseq (fun D'' y hy => hsum M' O D'' y.1 y.2 hy) fun _ => subset_rfl
    · -- the premise
      intro D' x p hsc hx hm
      obtain ⟨⟨O, hO⟩, hpD⟩ := hm
      have h1 := he γ x (p, q.2.set O) hO D'
        (Finset.union_subset hsc (supp_of_supports_ret hx)) hpD
      rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, hτ, Tree.ret_bind] at h1
      have e1 : (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup)) :
            CTm T Γ (.prod k m') (.lab (.prod k m))).den γ =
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
  unfold RelAtRev
  rw [e2]
  refine E.bindN (monotone_namesPost _) monotone_const (s.funSupports_den γ)
    (s.funSupports_den γ) hsub hqD hloop fun D' x p' hDD hx hp' hm => ?_
  obtain ⟨O, hO⟩ := hm
  have h1 := (hs γ x (p', q.2.set O) hO D' (Finset.union_subset (hsub.trans hDD) hx) hp').names
    hE hW1 (hsub.trans hDD) hp'
  rw [postD_set] at h1
  exact E.refl (monotone_namesPost _) monotone_const hp' h1

theorem CEqLabRev.proof_fixUnif_pool (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} {s : CTm T Γ l (.lab k)} {h : CTm T Γ m' (.lab m)}
    {t : CTm T Γ (.prod k m) (.lab m)} {t' : CTm T Γ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : h.KeepsNames M) (hs : CValidLabRev L s K) (ht : CValidLabRev (.prod K M) t M)
    (ht' : CValidLabRev (.prod K M') t' M') (hh : CValidLabRev M' h M)
    (he : CEqLabRev (EqSemRev.pool T hE hI hW1 hL) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRev (EqSemRev.pool T hE hI hW1 hL) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabRev.proof_fixUnifN hE hW1 (EqSemRev.proof_pool_unifN T hE hI hW1 hL) hp hk hs ht ht' hh he

end Rules

end Ref

end SSA
