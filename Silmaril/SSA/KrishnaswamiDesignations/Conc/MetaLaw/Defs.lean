module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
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

/-- The axioms are closed under frame. -/
def CAx.FrameClosed (Ax : CAx T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}
    (F : CAssn T Γ), Ax L r r' P → Ax (L.star F) r r' (P.star F)

/-- A judgement of `Ty` is one of `Ty` beside a frame: the empty one. -/
theorem CJudg.FrameImage.of {Ty : CJudg T 𝓔 → Prop} {j : CJudg T 𝓔} (h : Ty j) :
    CJudg.FrameImage Ty j := by
  have h' := CJudg.FrameImage.mk (Assn.emp : CAssn T j.ctx) h
  rwa [CJudg.star_emp] at h'

/-- A typing of a region beside a frame, as an image. -/
theorem CJudg.FrameImage.reg {Ty : CJudg T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (F : CAssn T Γ)
    (h : Ty (.reg μ L r P ε)) : CJudg.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  CJudg.FrameImage.mk (j := .reg μ L r P ε) F h

/-- `(R ⊢ X ∗ ⊤)` gives `(R ∗ F ⊢ X ∗ ⊤)`. -/
theorem Assn.star_entails_star_top {R X F : Assn I Γ} (h : R.Entails (X.star .top)) :
    (R.star F).Entails (X.star .top) := fun γ _ hw =>
  Ref.star_mono (Q' := Assn.top) (Ref.entails_refl X) (fun _ _ _ => trivial) γ
    (Assn.star_assoc_mp γ (Assn.star_mono_left h F γ hw))

/-! ### Substitution -/

/-- The axioms are closed under substitution. -/
def CAx.SubstClosed (Ax : CAx T) : Prop :=
  ∀ {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (σ : MSubst ξ ζ),
    Ax L r r' P → Ax (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all)

theorem CTm.subst_ren_swap {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A B : S.Ty} (r : CTm T (B :: A :: Γ) ξ.c.c l P) (σ : MSubst ξ ζ) :
    (r.ren MRen.swap9BA).subst σ.liftC.liftC = (r.subst σ.liftC.liftC).ren MRen.swap9BA := by
  rw [← CTm.subst_ofRen, ← CTm.subst_ofRen, CTm.subst_subst, CTm.subst_subst,
    MSubst.swap_comp_lift]

theorem CTm.subst_ren_wk_lift {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A B : S.Ty} (r : CTm T (B :: Γ) ξ.c l P) (σ : MSubst ξ ζ) :
    (r.ren (MRen.wkC (A := A)).liftC).subst σ.liftC.liftC =
      (r.subst σ.liftC).ren MRen.wkC.liftC := by
  rw [← CTm.subst_ofRen, ← CTm.subst_ofRen, CTm.subst_subst, CTm.subst_subst,
    MSubst.wk_lift_comp_lift]

theorem Assn.substS_ren_wk_lift {Γ Δ : Ctx S} {A B : S.Ty} (Q : Assn I (B :: Γ))
    (σ : Subst Γ Δ) :
    (Q.ren (Ren.wk (A := A)).lift).substS σ.lift.lift = (Q.substS σ.lift).ren Ren.wk.lift := by
  rw [← Assn.substS_ofRen, ← Assn.substS_ofRen, Assn.substS_substS, Assn.substS_substS,
    Subst.wk_lift_comp_lift]

end Ref

end SSA.Designated
