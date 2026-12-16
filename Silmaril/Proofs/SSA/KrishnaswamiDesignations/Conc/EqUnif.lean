module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqUnif.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem _root_.SSA.Designated.SC.EqSem.proof_ofSafe_unif (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (EqSem.ofSafe T hE hW1).Unif :=
  fun _ _ _ hc hc' hτ hJ _ hs hs' _ _ _ _ hsc hx hm =>
    ⟨Machine.SafeDRev.dagger hc hs hsc hx hm,
      Machine.SafeDRev.dagger hc' hs' hsc
        (Tree.supports_ret_iff.2 fun π hπ => by
          rw [hτ π (fun a ha => hπ a (hsc ha)), Tree.supports_ret_iff.1 hx π hπ])
        ⟨hJ _ _ hm.1, hm.2⟩⟩

section Rules

variable {E : EqSem T} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEqLab.proof_exLab {A : S.Ty} {M : LTyR T.parts (A :: Γ) k}
    {t t' : CTm T Γ ξ l (.lab k)}
    (h : CEqLab E L.wk t.wkG t'.wkG M) : CEqLab E L t t' M.ex := fun γ e q hq D hD hqD => by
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
  unfold SC.RelAt at h1
  rw [CTm.den_wkG, CTm.den_wkG, postD_wk] at h1
  exact RelAt.forget E (Finset.subset_union_left.trans hD)
    (supports_mono hD ((t.funSupports_den γ).apply e))
    (supports_mono hD ((t'.funSupports_den γ).apply e)) hqD h1

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem _root_.SSA.Designated.SC.CEqLab.proof_fixUnifOn
    {P : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z],
      Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) → (X → Z) → Prop}
    (hU : E.UnifOn P) {m m' : S.LTy} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
    {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
    {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ e, h.den γ e = Tree.ret (τ e)) → P (supp γ) (postD M γ o) τ)
    (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M)
    (he : CEqLab E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab E L (.fix s t) (h.ssubst (.fix s t')) M := fun γ e q hq D hD hqD => by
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
      (supports_ret_of (Finset.subset_union_right.trans hD))
      ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
    · -- the typing of `h`
      rintro x p ⟨O, hO⟩
      have h1 := hh γ x (p, q.2.set O) hO (supp p ∪ (supp γ ∪ supp x)) Finset.subset_union_right
        Finset.subset_union_left
      unfold SC.SafeAt at h1
      rw [hτ] at h1
      have h2 := h1.unfold.ret _ rfl
      rw [postD_set] at h2
      exact h2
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
  unfold SC.RelAt
  rw [e2]
  refine E.bindN (monotone_namesPost _) monotone_const (s.funSupports_den γ)
    (s.funSupports_den γ) hsub hqD hloop fun D' x p' hDD hx hp' hm => ?_
  obtain ⟨O, hO⟩ := hm
  have h1 := (hs γ x (p', q.2.set O) hO D' (Finset.union_subset (hsub.trans hDD) hx) hp').names
    hE hW1 (hsub.trans hDD) hp'
  rw [postD_set] at h1
  exact E.refl (monotone_namesPost _) monotone_const hp' h1

end Rules

end Ref

end SSA.Designated
