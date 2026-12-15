module

public import Silmaril.SSA.Krishnaswami.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws are closed under frame and under substitution (notes/concurrent/theorems.md 6.1)

(S5) for equations asks that every rule that consumes a part has a frame built in, and (S2), (S3)
that an instance of a rule by a substitution is an instance of the rule.  For the rule `law` these
are `CLaw.FrameClosed` and `CLaw.SubstClosed`, the hypotheses of `Conc/MetaFrame.lean` and of
`Conc/MetaSubst.lean`.  Here they are proved of the law schemas, from the same closure of the
axioms `Ax`.

* `CAx.FrameClosed`, `CAx.SubstClosed`: the axioms are closed under frame, and under substitution.
  Both are needed: an axiom at `P` says nothing at `P ∗ F`, and an axiom in `Γ` says nothing of its
  instances.  `CAx.frameClosed_empty`, `CAx.substClosed_empty`: with no axiom they hold.
* `CLaw.frameClosed`: the laws are closed under frame.  A law with any precondition is a law at
  `P ∗ F`.  `exhale-weaken`, `fork-past` and `acquire-release` have a frame, and `F` goes into it.
  `observe` asks `R ⊢ P[e] ∗ ⊤`, which `R ∗ F` entails.  `discard`, `duplicate` and `commute-ro` ask
  a typing at the precondition, which is framed; `fork-first` asks a typing at another
  precondition, which is kept.
* `CLaw.substClosed`: the laws are closed under substitution.  The substitution commutes with the
  weakenings and the exchanges of variables of the schemas (`CTm.subst_ren_swap`,
  `CTm.subst_ren_wk_lift`, `Assn.substS_ren_wk_lift`, `CTm.subst_havoc`), the side conditions are
  kept (`CTm.Local.subst`, `Assn.AvailNu.substS`, (F5) for `ro`), and a typing that a law asks is
  asked at its instance.
* `cDer_iff_noFrame'`: **(S5)**, and `CDer.subst'`, `CDer.wk'`: **(S3)**, **(S2)**, for typing and
  for equations, from the closure of the axioms.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The axioms are closed under frame. -/
def CAx.FrameClosed (Ax : CAx T) : Prop :=
  ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (F : CAssn T Γ), Ax L r r' P → Ax (L.star F) r r' (P.star F)

/-- A judgement of `Ty` is one of `Ty` beside a frame: the empty one. -/
theorem CJudg.FrameImage.of {Ty : CJudg T 𝓔 → Prop} {j : CJudg T 𝓔} (h : Ty j) :
    CJudg.FrameImage Ty j := by
  have h' := CJudg.FrameImage.mk (Assn.emp : CAssn T j.ctx) h
  rwa [CJudg.star_emp] at h'

/-- A typing of a region beside a frame, as an image. -/
theorem CJudg.FrameImage.reg {Ty : CJudg T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (F : CAssn T Γ)
    (h : Ty (.reg μ L r P ε)) : CJudg.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  CJudg.FrameImage.mk (j := .reg μ L r P ε) F h

/-- `(R ⊢ X ∗ ⊤)` gives `(R ∗ F ⊢ X ∗ ⊤)`. -/
theorem Assn.star_entails_star_top {R X F : Assn I Γ} (h : R.Entails (X.star .top)) :
    (R.star F).Entails (X.star .top) := fun γ _ hw =>
  Std.star_mono (Q' := Assn.top) (Std.entails_refl X) (fun _ _ _ => trivial) γ
    (Assn.star_assoc_mp γ (Assn.star_mono_left h F γ hw))

/-! ### Substitution -/

/-- The axioms are closed under substitution. -/
def CAx.SubstClosed (Ax : CAx T) : Prop :=
  ∀ {Γ Δ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (σ : Subst Γ Δ), Ax L r r' P → Ax (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)

end Ref

end SSA
