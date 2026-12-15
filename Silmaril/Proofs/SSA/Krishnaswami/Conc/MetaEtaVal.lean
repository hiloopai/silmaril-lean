module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRewrite.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEtaVal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem Model.proof_substEnv_pair_proj {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    I.substEnv ((Subst.pair (A := A) (B := B)).comp
      (((Subst.id Γ).cons (.letpair v (.var (.s .z)))).cons (.letpair v (.var .z)))) =
    I.substEnv ((Subst.id Γ).cons v) := by
  funext γ
  rw [Model.substEnv_comp, I.substEnv_cons, I.substEnv_cons, I.substEnv_cons]
  unfold Subst.pair
  rw [I.substEnv_cons, I.substEnv_wk₂]
  simp only [Model.val, Model.var]

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

theorem GenReg.proof_newlock_precise_aux {t : CTm T Γ l .reg}
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (R₀ : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) l .reg), t = .newlock R₀ r →
      (∀ γ, Precise T.sem (R₀.at γ)) ∨ P.Entails .bot := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro R₀ r ht
    subst ht
    obtain ⟨_, _, _, _, hpr, _, _⟩ := CStep.newlock_inv hc hs
    exact .inl hpr
  | or _ _ hP ih₁ ih₂ =>
    intro R₀ r ht
    rcases ih₁ R₀ r ht with h₁ | h₁
    · exact .inl h₁
    rcases ih₂ R₀ r ht with h₂ | h₂
    · exact .inl h₂
    exact .inr fun γ w hw => (hP γ hw).elim (fun h => h₁ γ h) fun h => h₂ γ h
  | @ex Γ l μ L t A P P₀ ε _ hP ih =>
    intro R₀ r ht
    subst ht
    rcases ih (R₀.ren Ren.wk) (r.ren Ren.wk.lift) rfl with h₁ | h₁
    · by_cases hA : Nonempty (I.ty A)
      · obtain ⟨a⟩ := hA
        refine .inl fun γ => ?_
        have := h₁ ((γ, a) : I.env (A :: Γ))
        rwa [show (R₀.ren Ren.wk).at ((γ, a) : I.env (A :: Γ)) = R₀.at γ from
          congrArg R₀.at (I.renEnv_wk γ a)] at this
      · exact .inr fun γ w hw => by
          obtain ⟨a, _⟩ := hP γ hw
          exact (hA ⟨a⟩).elim
    · exact .inr fun γ w hw => by
        obtain ⟨a, ha⟩ := hP γ hw
        exact h₁ _ ha
  | bot hP =>
    intro _ _ _
    exact .inr hP

variable (hC : 𝓔.ThreadCongr) (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
  (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hC hS hI hE hE'

theorem CDerOn.proof_prod_eta {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (.prod A B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    (((Subst.id Γ).cons (.letpair v (.var (.s .z)))).cons (.letpair v (.var .z)))
  simp only [CJudg.subst] at h₁
  rw [LTyR.substS_wk_cons, LTyR.substS_wk_cons, LTyR.substS_id, CEffAlg.subst_wk_cons,
    CEffAlg.subst_wk_cons, 𝓔.subst_id, CTm.subst_subst] at h₁
  have h₂ := h₁.sim hC (hS _ rfl) hE hE'
    ((CTm.Sim.refl r).subst (Model.proof_substEnv_pair_proj v))
  refine .conseq (hS _ rfl) _ h₂ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val (.letpair v (.var (.s .z))) γ, T.parts.val (.letpair v (.var .z)) γ)
    rw [T.parts.substEnv_id]
    simp only [Model.val, Model.var]

end Ref

end SSA
