module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaBetaLab.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaLawLeft

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawLeft.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- The effect of the rest of a region is below the effect of the region. -/
theorem CEffAlg9BA.le_seq_right (P : CAssnD16 T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  CEffAlg9BA.proof_le_seq_right P g ε

/-- The identity substitution, in a term. -/
theorem CTm9BA.subst_id {l : S.LTy} {K : S.CTy} (t : CTm9BA T Γ ξ l K) : t.subst (MSubst.id ξ) = t :=
  CTm9BA.proof_subst_id t

/-- A value put for a variable that the term does not have. -/
theorem CTm9BA.wk_subst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTm9BA T Γ ξ l K)
    (v : Tm S .pure ξ.ctx A) : (r.wk (A := A)).subst₁ v = r := by
  rw [CTm9BA.subst₁, CTm9BA.wk_eq_subst, CTm9BA.subst_subst, MSubst.one, MSubst.wkC_comp_consC,
    CTm9BA.subst_id]

/-- A logical term put for a ghost variable that the term does not have. -/
theorem CTm9BA.wkG_gsubst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTm9BA T Γ ξ l K)
    (e : Tm S .pure Γ A) : (r.wkG (A := A)).gsubst₁ e = r :=
  CTm9BA.proof_wkG_gsubst₁ r e

/-- `r[e/y]` for a ghost variable `y`, weakened by a ghost variable. -/
theorem CTm9BA.gsubst₁_wkG {l : S.LTy} {A B : S.Ty} (r : CTm9BA T (A :: Γ) ξ.g l .reg)
    (e : Tm S .pure Γ A) :
    (r.ren (MRen.wkG (A := B)).liftG).gsubst₁ (e.ren Ren.wk) = (r.gsubst₁ e).wkG :=
  CTm9BA.proof_gsubst₁_wkG r e

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}

theorem GenReg9BA.observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg9BA Sg Ax R (CDerOn9BA Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T (A :: Γ) ξ.g l .reg) (e : Tm S .pure Γ A)
      (P' : CAssnD16 T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftAD16 T (Q.subst e)).star .top) →
      CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P' ε) :=
  @GenReg9BA.proof_observe_beta_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ ξ R μ l L t P ε hS hE hE' h

theorem GenReg9BA.observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg9BA Sg Ax R (CDerOn9BA Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T Γ ξ l .reg) (P' : CAssnD16 T Γ),
      t = .observe A Q r.wkG → P'.Entails P → CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P' ε) :=
  @GenReg9BA.proof_observe_discard_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ ξ R μ l L t P ε hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), `observe-discard`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε`, for `r` without `x`, gives
`Γ | k : L ⊢ r : P ! ε`. -/
theorem CDerOn9BA.observe_discard {A : S.Ty} {Q : AssnD16 I (A :: Γ)} {r : CTm9BA T Γ ξ l .reg}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.observe A Q r.wkG) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε) :=
  GenReg9BA.observe_discard_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r P rfl fun _ _ hw => hw

/-- The law `observe-discard` with the typing of the left side only. -/
theorem CDerOn9BA.observeDiscard_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
    {r : CTm9BA T Γ ξ l .reg} (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part L (.observe A Q r.wkG) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (.observe A Q r.wkG) r P) :=
  .law hc (Ty := fun _ => False) (.observeDiscard Q r) (fun _ h => h.elim) h
    (h.observe_discard hS hI hE hE')

/-- **(S7), `observe`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε` and `P ⊢ Q[e/x] ∗ ⊤` give
`Γ | k : L ⊢ r[e/x] : P ! ε`. -/
theorem CDerOn9BA.observe_beta {A : S.Ty} {Q : AssnD16 I (A :: Γ)} {r : CTm9BA T (A :: Γ) ξ.g l .reg}
    (e : Tm S .pure Γ A) (hQ : P.Entails ((liftAD16 T (Q.subst e)).star .top))
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.observe A Q r) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P ε) :=
  GenReg9BA.observe_beta_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r e P rfl (fun _ _ hw => hw) hQ

/-- The law `observe` with the typing of the left side only. -/
theorem CDerOn9BA.observeLaw_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
    {r : CTm9BA T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hf : ∀ γ, (P.sat γ).Nonempty → (Q.fam γ).Functional)
    (hQ : P.Entails ((liftAD16 T (Q.subst e)).star .top))
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg .part L (.observe A Q r) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.eqReg b L (.observe A Q r) (r.gsubst₁ e) P) :=
  .law hc (Ty := fun _ => False) (.observe e r hf hQ) (fun _ h => h.elim) h
    (h.observe_beta hS hI hE hE' e hQ)

end Laws

end Ref

end SSA
