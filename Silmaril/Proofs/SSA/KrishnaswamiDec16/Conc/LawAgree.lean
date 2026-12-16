module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.LawAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

theorem proof_agreeAt_observeD16 (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : AssnD16 I (A :: Γ)} {R : CAssnD16 T Γ}
    (e : Tm S .pure Γ A) (r : CTmD16 T (A :: Γ) l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftAD16 T (P.subst e)).star .top)) :
    AgreeAtD16 (.observe A P r) (r.subst₁ e) R := by
  refine fun γ q hq D hD hqD => ?_
  have hne : ((R).sat γ).Nonempty := ⟨q, hq⟩
  refine ⟨I.ty A, inferInstance, I.observe A (P.fam γ), Tree.ret (I.val e γ), (CTmD16.lam r).den γ,
    den_observeD16 P r γ, ?_, (supports_observeD16 P γ).mono (Finset.coe_subset.2 hD),
    Machine.supports_ret_of_supp ((supp_valD16 (I := I) e γ).trans hD), funSupports_lamD16 r γ hD,
    fun _ _ => ?_⟩
  · rw [CTmD16.den_subst₁, Tree.thrF_ret, Tree.ret_bind]
    rfl
  · exact Machine.agreeNom_observeD16 hW1 (hf γ hne) (state_mem_starD16 (P := P.subst e) (hR γ hq)) D

theorem proof_safeRet_observe_invD16 {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional) {X : Type}
    [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    ∃ e : I.ty A, p.1 ∈ SepAlg.star (𝓟.sat e) Set.univ := by
  obtain ⟨hnf, -⟩ := Machine.SafeDRev.first_step (M := I.Mt) (k := .inr (.observe A)) (v := 𝓟) hs
  have hne : observeSet 𝓟 p.1 ≠ ∅ := fun h0 =>
    hnf ((Machine.withGhostT_step_observeD16 (M₀ := I.mach) hf p.1).trans (by
      rw [h0]
      unfold orFault
      split
      · rfl
      · exact absurd rfl ‹_›))
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, w₀, p₀, hj, hp, -⟩ := ho
  exact ⟨e, p₀, w₀, hp, trivial, join_comm hj⟩

theorem proof_safeRet_act_invD16 {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none := by
  obtain ⟨hnf, -⟩ := Machine.SafeDRev.first_step (M := I.Mt) (k := .inl f) (v := a) hs
  have e := Machine.only_step_of (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStepD16 𝔸 (actSigOf S I.base) (TyDen I.base) W)
    (a := ActSig.Act.mk (S := I.sig) (.inl f) a) trivial p.1
  exact fun h1 => hnf (e.trans h1)

theorem proof_bind_twoD16 {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₁) (fun x => Tree.bind (Tree.thrF t₂) fun y => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₁ fun x => Tree.bind t₂ fun y => Tree.ret (x, y))) K := by
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_bind_two'D16 {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₂) (fun y => Tree.bind (Tree.thrF t₁) fun x => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₂ fun y => Tree.bind t₁ fun x => Tree.ret (x, y))) K := by
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_supports_twoD16 {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₁ fun x => Tree.bind t₂ fun y => (Tree.ret (x, y) : I.T (X₁ × X₂))) := by
  have hk : FunSupports (↑D : Set 𝔸)
      (fun x : X₁ => Tree.bind t₂ fun y => (Tree.ret (x, y) : I.T (X₁ × X₂))) := by
    intro π hπ x
    rw [Tree.smul_bind, h₂ π hπ]
    congr 1
    funext y
    rw [Tree.smul_ret]
    show Tree.ret (π • x, π • π⁻¹ • y) = _
    rw [smul_inv_smul]
  have h := Tree.supports_bind h₁ hk
  rwa [Set.union_self] at h

theorem proof_supports_two'D16 {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₂ fun y => Tree.bind t₁ fun x => (Tree.ret (x, y) : I.T (X₁ × X₂))) := by
  have hk : FunSupports (↑D : Set 𝔸)
      (fun y : X₂ => Tree.bind t₁ fun x => (Tree.ret (x, y) : I.T (X₁ × X₂))) := by
    intro π hπ y
    rw [Tree.smul_bind, h₁ π hπ]
    congr 1
    funext x
    rw [Tree.smul_ret]
    show Tree.ret (π • π⁻¹ • x, π • y) = _
    rw [smul_inv_smul]
  have h := Tree.supports_bind h₂ hk
  rwa [Set.union_self] at h

theorem proof_funSupports_ccont₂D16 {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : CTmD16 T (B :: A :: Γ) l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    FunSupports (↑D : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) := by
  intro π hπ p
  have h : π • r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) =
      r.den (π • (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ))) := CTmD16.den_smul π r _
  rw [h]
  show r.den ((π • γ, π • j₁ p.1), π • j₂ p.2) = r.den ((γ, j₁ (π • p.1)), j₂ (π • p.2))
  rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hD ha)), hj₁, hj₂]

theorem proof_den_lam_applyD16 {A : S.Ty} (r : CTmD16 T (A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A) :
    (CTmD16.lam r).den γ a = r.den (γ, a) := by
  simp only [CTmD16.den]

theorem proof_safeRet_observe_fun {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    𝓟.Functional := by
  obtain ⟨hnf, -⟩ := Machine.SafeDRev.first_step (M := I.Mt) (k := .inr (.observe A)) (v := 𝓟) hs
  exact Machine.only_mem (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStepD16 𝔸 (actSigOf S I.base) (TyDen I.base) W) hnf

theorem proof_agreeAt_observeDiscard (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} (P : AssnD16 I (A :: Γ))
    {R : CAssnD16 T Γ} (r : CTmD16 T Γ l .reg) : AgreeAtD16 (.observe A P r.wk) r R := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTmD16.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance, Tree.bind (I.observe A (P.fam γ)) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun hs _ => ?_⟩
  · rw [den_observeD16, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [proof_den_lam_applyD16, CTmD16.den_wk, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (s := (↑D : Set 𝔸)) (t := (↑D : Set 𝔸))
      ((supports_observeD16 P γ).mono (Finset.coe_subset.2 hD))
      (fun π _ _ => Tree.smul_ret π _ :
        FunSupports (↑D : Set 𝔸) fun _ : I.ty A => (Tree.ret PUnit.unit : I.T PUnit))
    rwa [Set.union_self] at h
  · have hf := proof_safeRet_observe_fun hs
    obtain ⟨e, he⟩ := proof_safeRet_observe_invD16 hf hs
    exact Machine.agreeNom_observe_discard hW1 hf he D

end Ref

end SSA
