module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

/-- The axioms are closed under frame. -/
def CAxD16.FrameClosed (Ax : CAxD16 T) : Prop :=
  ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (F : CAssnD16 T Γ), Ax L r r' P → Ax (L.star F) r r' (P.star F)

/-- A judgement of `Ty` is one of `Ty` beside a frame: the empty one. -/
theorem CJudgD16.FrameImage.of {Ty : CJudgD16 T 𝓔 → Prop} {j : CJudgD16 T 𝓔} (h : Ty j) :
    CJudgD16.FrameImage Ty j := by
  have h' := CJudgD16.FrameImage.mk (AssnD16.emp : CAssnD16 T j.ctx) h
  rwa [CJudgD16.star_emp] at h'

/-- A typing of a region beside a frame, as an image. -/
theorem CJudgD16.FrameImage.reg {Ty : CJudgD16 T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (F : CAssnD16 T Γ)
    (h : Ty (.reg μ L r P ε)) : CJudgD16.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  CJudgD16.FrameImage.mk (j := .reg μ L r P ε) F h

/-- `(R ⊢ X ∗ ⊤)` gives `(R ∗ F ⊢ X ∗ ⊤)`. -/
theorem AssnD16.star_entails_star_top {R X F : AssnD16 I Γ} (h : R.Entails (X.star .top)) :
    (R.star F).Entails (X.star .top) := fun γ _ hw =>
  Std.star_monoD16 (Q' := AssnD16.top) (Std.entails_reflD16 X) (fun _ _ _ => trivial) γ
    (AssnD16.star_assoc_mp γ (AssnD16.star_mono_left h F γ hw))

/-! ### Substitution -/

/-- The axioms are closed under substitution. -/
def CAxD16.SubstClosed (Ax : CAxD16 T) : Prop :=
  ∀ {Γ Δ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (σ : Subst Γ Δ), Ax L r r' P → Ax (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)

end Ref

end SSA
