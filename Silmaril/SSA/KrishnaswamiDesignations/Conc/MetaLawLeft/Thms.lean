module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaBetaLab.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaLawLeft

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLawLeft.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- The effect of the rest of a region is below the effect of the region. -/
theorem CEffAlg.le_seq_right (P : CAssn T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  CEffAlg.proof_le_seq_right P g ε

/-- A functional family has one witness in a state: `P[e/x] ∗ F` and `P[e₀/x] ∗ F₀` of one state give
`e = e₀`. -/
theorem val_eq_of_functional {A : S.Ty} {P : Assn I (A :: Γ)} {γ : I.env Γ}
    (hf : (P.fam γ).Functional) {e e₀ : Tm S .pure Γ A} {F F₀ : CAssn T Γ} {w : LPart 𝔸 W T.Fml}
    (h : w ∈ ((liftA T (P.subst e)).star F).sat γ)
    (h₀ : w ∈ ((liftA T (P.subst e₀)).star F₀).sat γ) : T.parts.val e γ = T.parts.val e₀ γ :=
  proof_val_eq_of_functional hf h h₀

/-- The identity substitution, in a formula. -/
theorem FmlIn.subst_id (Q : FmlIn T Γ) : Q.subst (Subst.id Γ) = Q :=
  FmlIn.proof_subst_id Q

/-- The identity substitution, in a term. -/
theorem CTm.subst_id {l : S.LTy} {K : S.CTy} (t : CTm T Γ ξ l K) : t.subst (MSubst.id ξ) = t :=
  CTm.proof_subst_id t

/-- A value put for a variable that the term does not have. -/
theorem CTm.wk_subst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTm T Γ ξ l K)
    (v : Tm S .pure ξ.ctx A) : (r.wk (A := A)).subst₁ v = r := by
  rw [CTm.subst₁, CTm.wk_eq_subst, CTm.subst_subst, MSubst.one, MSubst.wkC_comp_consC,
    CTm.subst_id]

/-- A logical term put for a ghost variable that the term does not have. -/
theorem CTm.wkG_gsubst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTm T Γ ξ l K)
    (e : Tm S .pure Γ A) : (r.wkG (A := A)).gsubst₁ e = r :=
  CTm.proof_wkG_gsubst₁ r e

/-- `r[e/y]` for a ghost variable `y`, weakened by a ghost variable. -/
theorem CTm.gsubst₁_wkG {l : S.LTy} {A B : S.Ty} (r : CTm T (A :: Γ) ξ.g l .reg)
    (e : Tm S .pure Γ A) :
    (r.ren (MRen.wkG (A := B)).liftG).gsubst₁ (e.ren Ren.wk) = (r.gsubst₁ e).wkG :=
  CTm.proof_gsubst₁_wkG r e

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) ξ.g l .reg) (e : Tm S .pure Γ A)
      (P' : CAssn T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftA T (Q.subst e)).star .top) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P' ε) :=
  @GenReg.proof_observe_beta_aux 𝔸 _ _ S 𝒟 𝒩 W _ I T 𝓔 Sg Ax Γ ξ R μ l L t P ε hS hE hE' h

theorem GenReg.observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T Γ ξ l .reg) (P' : CAssn T Γ),
      t = .observe A Q r.wkG → P'.Entails P → CDerOn Sg 𝓔 Ax R (.reg μ L r P' ε) :=
  @GenReg.proof_observe_discard_aux 𝔸 _ _ S 𝒟 𝒩 W _ I T 𝓔 Sg Ax Γ ξ R μ l L t P ε hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), `observe-discard`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε`, for `r` without `x`, gives
`Γ | k : L ⊢ r : P ! ε`. -/
theorem CDerOn.observe_discard {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T Γ ξ l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.observe A Q r.wkG) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  GenReg.observe_discard_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r P rfl fun _ _ hw => hw

/-- The law `observe-discard` with the typing of the left side only. -/
theorem CDerOn.observeDiscard_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T Γ ξ l .reg} (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.observe A Q r.wkG) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.observe A Q r.wkG) r P) :=
  .law hc (Ty := fun _ => False) (.observeDiscard Q r) (fun _ h => h.elim) h
    (h.observe_discard hS hI hE hE')

/-- **(S7), `observe`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε` and `P ⊢ Q[e/x] ∗ ⊤` give
`Γ | k : L ⊢ r[e/x] : P ! ε`. -/
theorem CDerOn.observe_beta {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) ξ.g l .reg}
    (e : Tm S .pure Γ A) (hQ : P.Entails ((liftA T (Q.subst e)).star .top))
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.observe A Q r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P ε) :=
  GenReg.observe_beta_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r e P rfl (fun _ _ hw => hw) hQ

/-- The law `observe` with the typing of the left side only. -/
theorem CDerOn.observeLaw_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hf : ∀ γ, (P.sat γ).Nonempty → (Q.fam γ).Functional)
    (hQ : P.Entails ((liftA T (Q.subst e)).star .top))
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.observe A Q r) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.observe A Q r) (r.gsubst₁ e) P) :=
  .law hc (Ty := fun _ => False) (.observe e r hf hQ) (fun _ h => h.elim) h
    (h.observe_beta hS hI hE hE' e hQ)

end Laws

end Ref

end SSA.Designated
