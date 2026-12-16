module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBetaLab.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaLawLeft

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawLeft.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

/-- The effect of the rest of a region is below the effect of the region. -/
theorem CEffAlgD16.le_seq_right (P : CAssnD16 T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  CEffAlgD16.proof_le_seq_right P g ε

/-- A functional family has one witness in a state: `P[e/x] ∗ F` and `P[e₀/x] ∗ F₀` of one state give
`e = e₀`. -/
theorem val_eq_of_functionalD16 {A : S.Ty} {P : AssnD16 I (A :: Γ)} {γ : I.env Γ}
    (hf : (P.fam γ).Functional) {e e₀ : Tm S .pure Γ A} {F F₀ : CAssnD16 T Γ} {w : LPart 𝔸 W T.Fml}
    (h : w ∈ ((liftAD16 T (P.subst e)).star F).sat γ)
    (h₀ : w ∈ ((liftAD16 T (P.subst e₀)).star F₀).sat γ) : T.parts.val e γ = T.parts.val e₀ γ :=
  proof_val_eq_of_functionalD16 hf h h₀

/-- The identity substitution, in a formula. -/
theorem FmlInD16.subst_id (Q : FmlInD16 T Γ) : Q.subst (Subst.id Γ) = Q :=
  FmlInD16.proof_subst_id Q

/-- The identity substitution, in a term. -/
theorem CTmD16.subst_id {l : S.LTy} {K : S.CTy} (t : CTmD16 T Γ l K) : t.subst (Subst.id Γ) = t :=
  CTmD16.proof_subst_id t

/-- A value put for a variable that the term does not have. -/
theorem CTmD16.wk_subst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTmD16 T Γ l K)
    (v : Tm S .pure Γ A) : (r.wk (A := A)).subst₁ v = r :=
  CTmD16.proof_wk_subst₁ r v

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}

theorem GenRegD16.observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTmD16 T (A :: Γ) l .reg) (e : Tm S .pure Γ A)
      (P' : CAssnD16 T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftAD16 T (Q.subst e)).star .top) →
      CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ e) P' ε) :=
  @GenRegD16.proof_observe_beta_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS hE hE' h

theorem GenRegD16.observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTmD16 T Γ l .reg) (P' : CAssnD16 T Γ),
      t = .observe A Q r.wk → P'.Entails P → CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P' ε) :=
  @GenRegD16.proof_observe_discard_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ R μ l L t P ε hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), `observe-discard`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε`, for `r` without `x`, gives
`Γ | k : L ⊢ r : P ! ε`. -/
theorem CDerOnD16.observe_discard {A : S.Ty} {Q : AssnD16 I (A :: Γ)} {r : CTmD16 T Γ l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.observe A Q r.wk) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) :=
  GenRegD16.observe_discard_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r P rfl fun _ _ hw => hw

/-- The law `observe-discard` with the typing of the left side only. -/
theorem CDerOnD16.observeDiscard_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
    {r : CTmD16 T Γ l .reg} (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.observe A Q r.wk) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.observe A Q r.wk) r P) :=
  .law hc (Ty := fun _ => False) (.observeDiscard Q r) (fun _ h => h.elim) h
    (h.observe_discard hS hI hE hE')

/-- **(S7), `observe`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε` and `P ⊢ Q[e/x] ∗ ⊤` give
`Γ | k : L ⊢ r[e/x] : P ! ε`. -/
theorem CDerOnD16.observe_beta {A : S.Ty} {Q : AssnD16 I (A :: Γ)} {r : CTmD16 T (A :: Γ) l .reg}
    (e : Tm S .pure Γ A) (hQ : P.Entails ((liftAD16 T (Q.subst e)).star .top))
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.observe A Q r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ e) P ε) :=
  GenRegD16.observe_beta_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r e P rfl (fun _ _ hw => hw) hQ

/-- The law `observe` with the typing of the left side only. -/
theorem CDerOnD16.observeLaw_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
    {r : CTmD16 T (A :: Γ) l .reg} (e : Tm S .pure Γ A)
    (hf : ∀ γ, (P.sat γ).Nonempty → (Q.fam γ).Functional)
    (hQ : P.Entails ((liftAD16 T (Q.subst e)).star .top))
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.observe A Q r) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.observe A Q r) (r.subst₁ e) P) :=
  .law hc (Ty := fun _ => False) (.observe e r hf hQ) (fun _ h => h.elim) h
    (h.observe_beta hS hI hE hE' e hQ)

end Laws

end Ref

end SSA
