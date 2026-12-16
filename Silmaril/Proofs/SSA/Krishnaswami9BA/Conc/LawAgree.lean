module

public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem proof_agreeAt_observe9BA (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : AssnD16 I (A :: Γ)} {R : CAssnD16 T Γ}
    (e : Tm S .pure Γ A) (r : CTm9BA T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftAD16 T (P.subst e)).star .top)) :
    AgreeAt9BA (.observe A P r) (r.gsubst₁ e) R := by
  refine fun γ q hq D hD hqD => ?_
  have hne : ((R).sat γ).Nonempty := ⟨q, hq⟩
  refine ⟨I.ty A, inferInstance, I.observe A (P.fam γ), Tree.ret (I.val e γ),
    fun a => r.den (γ, a),
    den_observe9BA P r γ, ?_, (supports_observeD16 P γ).mono (Finset.coe_subset.2 hD),
    Machine.supports_ret_of_supp ((supp_valD16 (I := I) e γ).trans hD),
    (r.funSupports_body γ).mono (Finset.coe_subset.2 hD),
    fun _ _ => ?_⟩
  · rw [CTm9BA.den_gsubst₁, Tree.thrF_ret, Tree.ret_bind]
  · exact Machine.agreeNom_observeD16 hW1 (hf γ hne) (state_mem_starD16 (P := P.subst e) (hR γ hq)) D

theorem proof_funSupports_ccont₂9BA {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    FunSupports (↑D : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) := by
  intro π hπ p
  have h : π • r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) =
      r.den (π • (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ))) := CTm9BA.den_smul π r _
  rw [h]
  show r.den ((π • γ, π • j₁ p.1), π • j₂ p.2) = r.den ((γ, j₁ (π • p.1)), j₂ (π • p.2))
  rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hD ha)), hj₁, hj₂]

theorem proof_agreeAt_observeDiscard9BA (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} (P : AssnD16 I (A :: Γ))
    {R : CAssnD16 T Γ} (r : CTm9BA T Γ ξ l .reg) : AgreeAt9BA (.observe A P r.wkG) r R := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm9BA.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance, Tree.bind (I.observe A (P.fam γ)) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun hs _ => ?_⟩
  · rw [den_observe9BA, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [CTm9BA.den_wkG, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (s := (↑D : Set 𝔸)) (t := (↑D : Set 𝔸))
      ((supports_observeD16 P γ).mono (Finset.coe_subset.2 hD))
      (fun π _ _ => Tree.smul_ret π _ :
        FunSupports (↑D : Set 𝔸) fun _ : I.ty A => (Tree.ret PUnit.unit : I.T PUnit))
    rwa [Set.union_self] at h
  · have hf := safeRet_observe_fun hs
    obtain ⟨e, he⟩ := safeRet_observe_invD16 hf hs
    exact Machine.agreeNom_observe_discard hW1 hf he D

end Ref

end SSA
