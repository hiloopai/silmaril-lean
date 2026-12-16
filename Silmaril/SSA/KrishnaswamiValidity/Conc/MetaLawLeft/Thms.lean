module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaBetaLab.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaLawLeft

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLawLeft.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- The effect of the rest of a region is below the effect of the region. -/
theorem Graded.CEffAlg.le_seq_right (P : CAssnD16 T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  Graded.CEffAlg.proof_le_seq_right P g ε

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}

theorem Graded.GenReg.observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T (A :: Γ) ξ.g l .reg) (e : Tm S .pure Γ A)
      (P' : CAssnD16 T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftAD16 T (Q.subst e)).star .top) →
      Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P' ε) :=
  @Graded.GenReg.proof_observe_beta_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ ξ R μ l L t P ε hS hE hE' h

theorem Graded.GenReg.observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T Γ ξ l .reg) (P' : CAssnD16 T Γ),
      t = .observe A Q r.wkG → P'.Entails P → Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P' ε) :=
  @Graded.GenReg.proof_observe_discard_aux 𝔸 _ _ S W _ I T 𝓔 Sg Ax Γ ξ R μ l L t P ε hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), `observe-discard`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε`, for `r` without `x`, gives
`Γ | k : L ⊢ r : P ! ε`. -/
theorem Graded.CDerOn.observe_discard {A : S.Ty} {Q : AssnD16 I (A :: Γ)} {r : CTm9BA T Γ ξ l .reg}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.observe A Q r.wkG) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  Graded.GenReg.observe_discard_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r P rfl fun _ _ hw => hw

/-- The law `observe-discard` with the typing of the left side only. -/
theorem Graded.CDerOn.observeDiscard_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
    {r : CTm9BA T Γ ξ l .reg} (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (.observe A Q r.wkG) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (.observe A Q r.wkG) r P) :=
  .law hc (Ty := fun _ => False) (.observeDiscard Q r) (fun _ h => h.elim) h
    (h.observe_discard hS hI hE hE')

/-- **(S7), `observe`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε` and `P ⊢ Q[e/x] ∗ ⊤` give
`Γ | k : L ⊢ r[e/x] : P ! ε`. -/
theorem Graded.CDerOn.observe_beta {A : S.Ty} {Q : AssnD16 I (A :: Γ)} {r : CTm9BA T (A :: Γ) ξ.g l .reg}
    (e : Tm S .pure Γ A) (hQ : P.Entails ((liftAD16 T (Q.subst e)).star .top))
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.observe A Q r) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P ε) :=
  Graded.GenReg.observe_beta_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r e P rfl (fun _ _ hw => hw) hQ

/-- The law `observe` with the typing of the left side only. -/
theorem Graded.CDerOn.observeLaw_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : AssnD16 I (A :: Γ)}
    {r : CTm9BA T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hf : ∀ γ, (P.sat γ).Nonempty → (Q.fam γ).Functional)
    (hQ : P.Entails ((liftAD16 T (Q.subst e)).star .top))
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg .part L (.observe A Q r) P ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L (.observe A Q r) (r.gsubst₁ e) P) :=
  .law hc (Ty := fun _ => False) (.observe e r hf hQ) (fun _ h => h.elim) h
    (h.observe_beta hS hI hE hE' e hQ)

end Laws

end Ref

end SSA
