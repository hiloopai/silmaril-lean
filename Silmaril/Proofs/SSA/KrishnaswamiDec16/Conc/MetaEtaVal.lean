module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaSimAt.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEtaVal.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

theorem ModelD16.proof_substEnv_pair_proj {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    I.substEnv ((Subst.pair (A := A) (B := B)).comp
      (((Subst.id Γ).cons (.letpair v (.var (.s .z)))).cons (.letpair v (.var .z)))) =
    I.substEnv ((Subst.id Γ).cons v) := by
  funext γ
  rw [ModelD16.substEnv_comp, I.substEnv_cons, I.substEnv_cons, I.substEnv_cons]
  unfold Subst.pair
  rw [I.substEnv_cons, I.substEnv_wk₂]
  simp only [ModelD16.val, ModelD16.var]

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {ε : 𝓔.E Γ}

theorem GenRegD16.proof_newlock_precise_aux {t : CTmD16 T Γ l .reg}
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (R₀ : FmlInD16 T Γ) (r : CTmD16 T (.base T.lck :: Γ) l .reg), t = .newlock R₀ r →
      ∀ γ, (P.sat γ).Nonempty → Precise T.sem (R₀.at γ) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro R₀ r ht γ hne
    subst ht
    obtain ⟨_, _, _, _, hpr, _, _⟩ := CStepD16.newlock_inv hc hs
    obtain ⟨w, hw⟩ := hne
    exact hpr γ ⟨w, hP γ hw⟩
  | or _ _ hP ih₁ ih₂ =>
    intro R₀ r ht γ hne
    obtain ⟨w, hw⟩ := hne
    exact (hP γ hw).elim (fun h => ih₁ R₀ r ht γ ⟨w, h⟩) fun h => ih₂ R₀ r ht γ ⟨w, h⟩
  | @ex Γ l μ L t A P P₀ ε _ hP ih =>
    intro R₀ r ht γ hne
    subst ht
    obtain ⟨w, hw⟩ := hne
    obtain ⟨a, ha⟩ := hP γ hw
    have := ih (R₀.ren Ren.wk) (r.ren Ren.wk.lift) rfl ((γ, a) : I.env (A :: Γ)) ⟨w, ha⟩
    rwa [show (R₀.ren Ren.wk).at ((γ, a) : I.env (A :: Γ)) = R₀.at γ from
      congrArg R₀.at (I.renEnv_wk γ a)] at this
  | bot hP =>
    intro _ _ _ γ hne
    obtain ⟨w, hw⟩ := hne
    exact (hP γ hw).elim

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

theorem CDerOnD16.proof_prod_eta {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (.prod A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  have h₁ := (h.letpair_inv hS hI hE hE').subst_typing (hS _ rfl) hE hE' trivial
    (((Subst.id Γ).cons (.letpair v (.var (.s .z)))).cons (.letpair v (.var .z)))
  simp only [CJudgD16.subst] at h₁
  rw [LTyRD16.substS_wk_cons, LTyRD16.substS_wk_cons, LTyRD16.substS_id, CEffAlgD16.subst_wk_cons,
    CEffAlgD16.subst_wk_cons, 𝓔.subst_id, CTmD16.subst_subst] at h₁
  have h₂ := h₁.sim (hS _ rfl) hE hE'
    ((CTmD16.Sim.refl r).subst (ModelD16.proof_substEnv_pair_proj v))
  refine .conseq (hS _ rfl) _ h₂ fun γ w hw => ⟨?_, ?_⟩
  · show w ∈ P.sat (T.parts.substEnv (Subst.id Γ) γ)
    rwa [T.parts.substEnv_id]
  · show T.parts.val v (T.parts.substEnv (Subst.id Γ) γ) =
      (T.parts.val (.letpair v (.var (.s .z))) γ, T.parts.val (.letpair v (.var .z)) γ)
    rw [T.parts.substEnv_id]
    simp only [ModelD16.val, ModelD16.var]

omit hI in
theorem CDerOnD16.proof_prod_eta_conv (hl : R false .letpair) {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (.prod A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst Subst.pair)) P ε) := by
  have h₁ : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk.wk (r.subst₁ v).wk.wk
      ((P.wk (A := A)).wk (A := B)) (𝓔.wk (𝓔.wk ε))) :=
    (h.wk_typing (hS _ rfl) hE hE' trivial A).wk_typing (hS _ rfl) hE hE' trivial B
  have h₂ : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk.wk (r.subst₁ v).wk.wk
      (((P.wk (A := A)).wk (A := B)).and (AssnD16.pairTop v)) (𝓔.wk (𝓔.wk ε))) :=
    .conseq (hS _ rfl) μ h₁ fun _ _ hw => hw.1
  refine .letpair hl μ (h₂.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_)
  rw [CTmD16.wk_eq_subst, CTmD16.wk_eq_subst, CTmD16.subst_subst, CTmD16.subst_subst]
  refine CTmD16.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
  obtain ⟨⟨γ, a⟩, b⟩ := δ
  have hw' : I.val v γ = (a, b) := (T.val_eq v γ).symm.trans hw
  rw [ModelD16.substEnv_comp, ModelD16.substEnv_comp, ModelD16.substEnv_ofRen, I.renEnv_wk,
    ModelD16.substEnv_ofRen, I.renEnv_wk, I.substEnv_cons, I.substEnv_id]
  unfold Subst.pair
  rw [I.substEnv_cons, I.substEnv_wk₂, hw']
  simp only [ModelD16.val, ModelD16.var]

omit hI in
theorem CDerOnD16.proof_sum_eta_conv (hk : R false .case) {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r : CTmD16 T (.sum A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) := by
  have h₁ : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk (r.subst₁ v).wk
      ((P.wk (A := A)).and (AssnD16.inlTop v)) (𝓔.wk ε)) :=
    .conseq (hS _ rfl) μ (h.wk_typing (hS _ rfl) hE hE' trivial A) fun _ _ hw => hw.1
  have h₂ : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk (r.subst₁ v).wk
      ((P.wk (A := B)).and (AssnD16.inrTop v)) (𝓔.wk ε)) :=
    .conseq (hS _ rfl) μ (h.wk_typing (hS _ rfl) hE hE' trivial B) fun _ _ hw => hw.1
  refine .subEffectReg (hS _ rfl) μ
    (.case hk μ (h₁.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_)
      (h₂.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_))
    (𝓔.join_le (𝓔.le_refl _ _) (𝓔.le_refl _ _))
  · rw [CTmD16.wk_eq_subst, CTmD16.subst_subst]
    refine CTmD16.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
    obtain ⟨γ, a⟩ := δ
    have hw' : I.val v γ = Sum.inl a := (T.val_eq v γ).symm.trans hw
    rw [ModelD16.substEnv_comp, ModelD16.substEnv_ofRen, I.renEnv_wk, I.substEnv_cons,
      I.substEnv_id, I.substEnv_cons, I.substEnv_wk, hw']
    simp only [ModelD16.val, ModelD16.var]
  · rw [CTmD16.wk_eq_subst, CTmD16.subst_subst]
    refine CTmD16.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
    obtain ⟨γ, a⟩ := δ
    have hw' : I.val v γ = Sum.inr a := (T.val_eq v γ).symm.trans hw
    rw [ModelD16.substEnv_comp, ModelD16.substEnv_ofRen, I.renEnv_wk, I.substEnv_cons,
      I.substEnv_id, I.substEnv_cons, I.substEnv_wk, hw']
    simp only [ModelD16.val, ModelD16.var]

theorem CDerOnD16.proof_sum_eta {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r : CTmD16 T (.sum A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) := by
  obtain ⟨h₁, h₂⟩ := h.case_inv hS hI hE hE'
  have k₁ : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk (r.subst₁ v).wk
      ((P.wk (A := A)).and (AssnD16.inlTop v)) (𝓔.wk ε)) := by
    refine h₁.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_
    rw [CTmD16.wk_eq_subst, CTmD16.subst_subst]
    refine CTmD16.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
    obtain ⟨γ, a⟩ := δ
    have hw' : I.val v γ = Sum.inl a := (T.val_eq v γ).symm.trans hw
    rw [ModelD16.substEnv_comp, ModelD16.substEnv_ofRen, I.renEnv_wk, I.substEnv_cons,
      I.substEnv_wk, I.substEnv_cons, I.substEnv_id, hw']
    simp only [ModelD16.val, ModelD16.var]
  have k₂ : CDerOnD16 Sg 𝓔 Ax R (.reg μ L.wk (r.subst₁ v).wk
      ((P.wk (A := B)).and (AssnD16.inrTop v)) (𝓔.wk ε)) := by
    refine h₂.simAt (hS _ rfl) (hS _ rfl) hE hE' ?_
    rw [CTmD16.wk_eq_subst, CTmD16.subst_subst]
    refine CTmD16.simAt_subst r fun δ ⟨_, _, hw⟩ => ?_
    obtain ⟨γ, a⟩ := δ
    have hw' : I.val v γ = Sum.inr a := (T.val_eq v γ).symm.trans hw
    rw [ModelD16.substEnv_comp, ModelD16.substEnv_ofRen, I.renEnv_wk, I.substEnv_cons,
      I.substEnv_wk, I.substEnv_cons, I.substEnv_id, hw']
    simp only [ModelD16.val, ModelD16.var]
  refine .conseq (hS _ rfl) μ
    (.or (hS _ rfl) μ (.exReg (hS _ rfl) μ k₁) (.exReg (hS _ rfl) μ k₂)) fun γ w hw => ?_
  rcases hv : T.parts.val v γ with a | b
  · exact Or.inl ⟨a, hw, hv⟩
  · exact Or.inr ⟨b, hw, hv⟩

end Ref

end SSA
