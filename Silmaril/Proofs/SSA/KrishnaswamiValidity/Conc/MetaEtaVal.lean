module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSimAt.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEtaVal.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {ε : 𝓔.E Γ}

theorem Graded.GenReg.proof_newlock_precise_aux {t : CTm9BA T Γ ξ l .reg}
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (R₀ : FmlInD16 T Γ) (r : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg), t = .newlock R₀ r →
      ∀ γ, (P.sat γ).Nonempty → Precise T.sem (R₀.at γ) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro R₀ r ht γ hne
    subst ht
    obtain ⟨_, _, _, _, hpr, _, _⟩ := Graded.CStep.newlock_inv hc hs
    obtain ⟨w, hw⟩ := hne
    exact hpr γ ⟨w, hP γ hw⟩
  | or _ _ hP ih₁ ih₂ =>
    intro R₀ r ht γ hne
    obtain ⟨w, hw⟩ := hne
    exact (hP γ hw).elim (fun h => ih₁ R₀ r ht γ ⟨w, h⟩) fun h => ih₂ R₀ r ht γ ⟨w, h⟩
  | @ex Γ ξ l μ L t A P P₀ ε _ hP ih =>
    intro R₀ r ht γ hne
    subst ht
    obtain ⟨w, hw⟩ := hne
    obtain ⟨a, ha⟩ := hP γ hw
    have := ih (R₀.ren Ren.wk) (r.ren MRen.wkG.liftC) rfl ((γ, a) : I.env (A :: Γ)) ⟨w, ha⟩
    rwa [show (R₀.ren Ren.wk).at ((γ, a) : I.env (A :: Γ)) = R₀.at γ from
      congrArg R₀.at (I.renEnv_wk γ a)] at this
  | bot hP =>
    intro _ _ _ γ hne
    obtain ⟨w, hw⟩ := hne
    exact (hP γ hw).elim

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

theorem Graded.CDerOn.proof_prod_eta {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm9BA T (.prod A B :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    ((MSubst.one (.letpair v (.var (.s .z)))).consC (.letpair v (.var .z)))
  simp only [Graded.CJudg.subst] at h₁
  erw [LTyRD16.substS_wk_cons, LTyRD16.substS_wk_cons, LTyRD16.substS_id, Graded.CEffAlg.subst_wk_cons,
    Graded.CEffAlg.subst_wk_cons, 𝓔.subst_id, CTm9BA.subst_subst] at h₁
  have h₂ := h₁.sim (hS _ rfl) hE hE'
    ((CTm9BA.Sim.refl r).subst (σ' := MSubst.one v) (ModelD16.substEnv_pair_proj v.lg))
  refine .conseq (hS _ rfl) _ h₂ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v.lg (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val (.letpair v.lg (.var (.s .z))) γ, T.parts.val (.letpair v.lg (.var .z)) γ)
    rw [T.parts.substEnv_id]
    simp only [ModelD16.val, ModelD16.var]

omit hI in
theorem Graded.CDerOn.proof_prod_eta_conv (hl : R false .letpair) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm9BA T (.prod A B :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) := by
  have h₁ : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.subst₁ v).wk.wk
      ((P.wk (A := A)).wk (A := B)) (𝓔.wk (𝓔.wk ε))) :=
    (h.wk_typing (hS _ rfl) hE hE' trivial A).wk_typing (hS _ rfl) hE hE' trivial B
  have h₂ : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk.wk (r.subst₁ v).wk.wk
      (((P.wk (A := A)).wk (A := B)).and (AssnD16.pairTop v.lg)) (𝓔.wk (𝓔.wk ε))) :=
    .conseq (hS _ rfl) μ h₁ fun _ _ hw => hw.1
  refine .letpair hl μ (h₂.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_)
  rw [CTm9BA.wk_eq_subst, CTm9BA.wk_eq_subst, CTm9BA.subst_subst, CTm9BA.subst_subst]
  refine CTm9BA.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
  obtain ⟨⟨γ, a⟩, b⟩ := δ
  have hw' : I.val v.lg γ = (a, b) := (T.val_eq v.lg γ).symm.trans hw
  simp only [MSubst.comp_all, MSubst.one, MSubst.consC_all, MSubst.id_all]
  rw [ModelD16.substEnv_comp, ModelD16.substEnv_comp, I.substEnv_wk, I.substEnv_wk,
    I.substEnv_cons, I.substEnv_id]
  show _ = I.substEnv Subst.pair _
  unfold Subst.pair
  rw [I.substEnv_cons, I.substEnv_wk₂, hw']
  simp only [ModelD16.val, ModelD16.var]

omit hI in
theorem Graded.CDerOn.proof_sum_eta_conv (hk : R false .case) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r : CTm9BA T (.sum A B :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) := by
  have h₁ : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk (r.subst₁ v).wk
      ((P.wk (A := A)).and (AssnD16.inlTop v.lg)) (𝓔.wk ε)) :=
    .conseq (hS _ rfl) μ (h.wk_typing (hS _ rfl) hE hE' trivial A) fun _ _ hw => hw.1
  have h₂ : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk (r.subst₁ v).wk
      ((P.wk (A := B)).and (AssnD16.inrTop v.lg)) (𝓔.wk ε)) :=
    .conseq (hS _ rfl) μ (h.wk_typing (hS _ rfl) hE hE' trivial B) fun _ _ hw => hw.1
  refine .subEffectReg (hS _ rfl) μ
    (.case hk μ (h₁.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_)
      (h₂.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_))
    (𝓔.join_le (𝓔.le_refl _ _) (𝓔.le_refl _ _))
  · rw [CTm9BA.wk_eq_subst, CTm9BA.subst_subst]
    refine CTm9BA.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
    obtain ⟨γ, a⟩ := δ
    have hw' : I.val v.lg γ = Sum.inl a := (T.val_eq v.lg γ).symm.trans hw
    erw [ModelD16.substEnv_comp, I.substEnv_wk, I.substEnv_cons, MSubst.id_all, I.substEnv_id,
      I.substEnv_cons, I.substEnv_wk, hw']
    simp only [Tm.lg, Tm.ren, Comp.incl_c_z, ModelD16.val, ModelD16.var]
  · rw [CTm9BA.wk_eq_subst, CTm9BA.subst_subst]
    refine CTm9BA.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
    obtain ⟨γ, a⟩ := δ
    have hw' : I.val v.lg γ = Sum.inr a := (T.val_eq v.lg γ).symm.trans hw
    erw [ModelD16.substEnv_comp, I.substEnv_wk, I.substEnv_cons, MSubst.id_all, I.substEnv_id,
      I.substEnv_cons, I.substEnv_wk, hw']
    simp only [Tm.lg, Tm.ren, Comp.incl_c_z, ModelD16.val, ModelD16.var]

theorem Graded.CDerOn.proof_sum_eta {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r : CTm9BA T (.sum A B :: Γ) ξ.c l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  obtain ⟨h₁, h₂⟩ := h.case_inv hS hI hE hE'
  have k₁ : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk (r.subst₁ v).wkG
      ((P.wk (A := A)).and (AssnD16.inlTop v.lg)) (𝓔.wk ε)) := by
    refine h₁.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_
    rw [CTm9BA.wkG_eq_subst, CTm9BA.subst_subst]
    refine CTm9BA.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
    obtain ⟨γ, a⟩ := δ
    have hw' : I.val v.lg γ = Sum.inl a := (T.val_eq v.lg γ).symm.trans hw
    erw [ModelD16.substEnv_comp, I.substEnv_cons, I.substEnv_wk, I.substEnv_cons, MSubst.id_all,
      I.substEnv_id, hw']
    simp only [Tm.lg, Tm.ren, Comp.incl_c_z, ModelD16.val, ModelD16.var]
  have k₂ : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk (r.subst₁ v).wkG
      ((P.wk (A := B)).and (AssnD16.inrTop v.lg)) (𝓔.wk ε)) := by
    refine h₂.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_
    rw [CTm9BA.wkG_eq_subst, CTm9BA.subst_subst]
    refine CTm9BA.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
    obtain ⟨γ, a⟩ := δ
    have hw' : I.val v.lg γ = Sum.inr a := (T.val_eq v.lg γ).symm.trans hw
    erw [ModelD16.substEnv_comp, I.substEnv_cons, I.substEnv_wk, I.substEnv_cons, MSubst.id_all,
      I.substEnv_id, hw']
    simp only [Tm.lg, Tm.ren, Comp.incl_c_z, ModelD16.val, ModelD16.var]
  refine .conseq (hS _ rfl) μ
    (.or (hS _ rfl) μ (.exReg (hS _ rfl) μ k₁) (.exReg (hS _ rfl) μ k₂)) fun γ w hw => ?_
  rcases hv : T.parts.val v.lg γ with a | b
  · exact Or.inl ⟨a, hw, hv⟩
  · exact Or.inr ⟨b, hw, hv⟩

end Ref

end SSA
