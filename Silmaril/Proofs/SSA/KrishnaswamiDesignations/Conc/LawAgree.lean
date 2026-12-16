module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LawAgree.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem proof_agreeAt_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAt (.observe A P r) (r.gsubst₁ e) R := by
  refine fun γ q hq D hD hqD => ?_
  have hne : ((R).sat γ).Nonempty := ⟨q, hq⟩
  refine ⟨I.ty A, inferInstance, I.observe A (P.fam γ), Tree.ret (I.val e γ),
    fun a => r.den (γ, a),
    den_observe P r γ, ?_, (supports_observe P γ).mono (Finset.coe_subset.2 hD),
    Machine.supports_ret_of_supp ((supp_val (I := I.toInterpretation) e γ).trans hD),
    (r.funSupports_body γ).mono (Finset.coe_subset.2 hD),
    fun _ _ => ?_⟩
  · rw [CTm.den_gsubst₁, Tree.thrF_ret, Tree.ret_bind]
  · exact Machine.agreeNom_observeD16 hW1 (hf γ hne) (state_mem_star (P := P.subst e) (hR γ hq)) D

theorem proof_safeRet_observe_inv {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional) {X : Type}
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

theorem proof_safeRet_act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none := by
  obtain ⟨hnf, -⟩ := Machine.SafeDRev.first_step (M := I.Mt) (k := .inl f) (v := a) hs
  have e := Machine.only_step_of (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStepD16 𝔸 (actSigOf S I.base) (TyDen I.base) W)
    (a := ActSig.Act.mk (S := I.sig) (.inl f) a) trivial p.1
  exact fun h1 => hnf (e.trans h1)

theorem proof_bind_two {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₁) (fun x => Tree.bind (Tree.thrF t₂) fun y => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₁ fun x => Tree.bind t₂ fun y => Tree.ret (x, y))) K := by
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_bind_two' {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₂) (fun y => Tree.bind (Tree.thrF t₁) fun x => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₂ fun y => Tree.bind t₁ fun x => Tree.ret (x, y))) K := by
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_supports_two {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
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

theorem proof_supports_two' {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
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

theorem proof_funSupports_ccont₂ {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : CTm T (B :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    FunSupports (↑D : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) := by
  intro π hπ p
  have h : π • r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) =
      r.den (π • (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ))) := CTm.den_smul π r _
  rw [h]
  show r.den ((π • γ, π • j₁ p.1), π • j₂ p.2) = r.den ((γ, j₁ (π • p.1)), j₂ (π • p.2))
  rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hD ha)), hj₁, hj₂]

theorem proof_safeRet_observe_fun {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    𝓟.Functional := by
  obtain ⟨hnf, -⟩ := Machine.SafeDRev.first_step (M := I.Mt) (k := .inr (.observe A)) (v := 𝓟) hs
  exact Machine.only_mem (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStepD16 𝔸 (actSigOf S I.base) (TyDen I.base) W) hnf

theorem proof_agreeAt_observeDiscard (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg) : AgreeAt (.observe A P r.wkG) r R := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance, Tree.bind (I.observe A (P.fam γ)) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun hs _ => ?_⟩
  · rw [den_observe, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [CTm.den_wkG, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (s := (↑D : Set 𝔸)) (t := (↑D : Set 𝔸))
      ((supports_observe P γ).mono (Finset.coe_subset.2 hD))
      (fun π _ _ => Tree.smul_ret π _ :
        FunSupports (↑D : Set 𝔸) fun _ : I.ty A => (Tree.ret PUnit.unit : I.T PUnit))
    rwa [Set.union_self] at h
  · have hf := proof_safeRet_observe_fun hs
    obtain ⟨e, he⟩ := proof_safeRet_observe_inv hf hs
    exact Machine.agreeNom_observe_discard hW1 hf he D

end Ref

end SSA.Designated
