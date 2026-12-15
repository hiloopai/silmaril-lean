module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFrame.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S5) Frame is admissible (notes/concurrent/theorems.md 6.1, proofs-syntax.md)

A judgement derivable with the rules `frame` is derivable without them, and with no other rule
than the derivation had: for every set of rules `R`,

```
CDerOn Sg 𝓔 Ax R j   →   CDerOn Sg 𝓔 Ax (R without frameReg and frameLab) j
```

* `CRule.NoFrame R`: the rules of `R` other than the two rules `frame`.
* `CJudg.FrameOK`: what the induction proves of a judgement: it is derivable beside every frame.
* `CDerOn.frameOK`: the induction.  `CDerOn.frame_reg`, `CDerOn.frame_lab`: frame, as an admissible
  rule of the system without it.
* `CDerOn.noFrame`: **(S5)**.  `cDer_iff_noFrame`: for all the rules.

It uses one law of the effect algebra: (F6), `CEffAlg.le_frame`, at `sub-effect`.

The frame is pushed to the leaves with no use of `conseq` or of `sub`, because an assertion is its
meaning: `(P ∨ P') ∗ F` and `(P ∗ F) ∨ (P' ∗ F)` are the same assertion, and so for (E3), (E7) and
the laws of `∗`.  Every rule that consumes a part has a frame built in, and the frame goes into it.
At `fork` the child is not framed; at `ro-inv` the premise is not framed, and the frame goes beside
the one of the conclusion.  At `then` the frame is under the `· δ` of the label type.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The rules of `R` other than the rules `frame`, of typing and of equality. -/
def CRule.NoFrame (R : CRule → Prop) (c : CRule) : Prop :=
  R c ∧ c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab

/-- `J ∗ F`: the frame beside the stoup type and the type. -/
noncomputable def CJudg.star : (j : CJudg T 𝓔) → CAssn T j.ctx → CJudg T 𝓔
  | .reg μ L r P ε, F => .reg μ (L.star F) r (P.star F) ε
  | .lab μ L t M, F => .lab μ (L.star F) t (M.star F)
  | .eqReg b L r r' P, F => .eqReg b (L.star F) r r' (P.star F)
  | .eqLab b L t t' M, F => .eqLab b (L.star F) t t' (M.star F)

/-- The judgements of `Ty` beside a frame. -/
inductive CJudg.FrameImage (Ty : CJudg T 𝓔 → Prop) : CJudg T 𝓔 → Prop
  | mk {j : CJudg T 𝓔} (F : CAssn T j.ctx) : Ty j → FrameImage Ty (j.star F)

/-- The laws are closed under frame: an instance of a law beside a frame is an instance of the law,
given the typings that the law has as premises beside frames. -/
def CLaw.FrameClosed (𝓔 : CEffAlg T) (Ax : CAx T) : Prop :=
  ∀ {Ty : CJudg T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (F : CAssn T Γ), CLaw 𝓔 Ax Ty b L r r' P →
    CLaw 𝓔 Ax (CJudg.FrameImage Ty) b (L.star F) r r' (P.star F)

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def CJudg.FrameOK (Sg : Specs I) (Ax : CAx T) (R : CRule → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : CAssn T Γ, CDerOn Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : CAssn T Γ, CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) b L r r' P => ∀ F : CAssn T Γ,
      CDerOn Sg 𝓔 Ax R (.eqReg b (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) b L t t' M => ∀ F : CAssn T Γ,
      CDerOn Sg 𝓔 Ax R (.eqLab b (L.star F) t t' (M.star F))

/-- What (S5) says of a judgement, in one form for the four. -/
theorem CJudg.FrameOK.apply {R : CRule → Prop} {j : CJudg T 𝓔} (h : j.FrameOK Sg Ax R)
    (F : CAssn T j.ctx) : CDerOn Sg 𝓔 Ax R (j.star F) := by
  cases j <;> exact h F

end Ref

end SSA
